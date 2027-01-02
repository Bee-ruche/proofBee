import Statements

/-- The encoding of `i` on `k + 1` bytes. -/
def bsCountEnc : Nat → Int → List Nat
  | 0, i => [(i % 2 ^ 7).toNat]
  | k + 1, i => ((i % 2 ^ 7).toNat + 2 ^ 7) :: bsCountEnc k (i / 2 ^ 7)

/-- `i` fits the `7 * (k + 1)` bits of `k + 1` bytes, its sign among them. -/
def BsCountFits (k : Nat) (i : Int) : Prop := -2 ^ (7 * k + 6) ≤ i ∧ i < 2 ^ (7 * k + 6)

theorem bsCount_length (k : Nat) : ∀ i, (bsCountEnc k i).length = k + 1 := by
  induction k with
  | zero => intro i; rfl
  | succ k ih => intro i; simp only [bsCountEnc, List.length_cons, ih]

theorem bsCount_pow (a : Nat) : (2 : Int) ^ (a + 7) = 128 * 2 ^ a := by
  rw [Int.pow_add, Int.mul_comm]
  rfl

theorem bsCount_fits_zero (i : Int) : BsCountFits 0 i ↔ -2 ^ 6 ≤ i ∧ i < 2 ^ 6 := Iff.rfl

theorem bsCount_fits_div (k : Nat) (i : Int) : BsCountFits k (i / 2 ^ 7) ↔ BsCountFits (k + 1) i := by
  unfold BsCountFits
  have p := bsCount_pow (7 * k + 6)
  rw [show 7 * k + 6 + 7 = 7 * (k + 1) + 6 by omega] at p
  rw [p]
  omega

theorem bsCount_fits_mono {k j : Nat} {i : Int} (h : BsCountFits k i) (hkj : k ≤ j) : BsCountFits j i := by
  induction hkj with
  | refl => exact h
  | @step m _ ih =>
    unfold BsCountFits at ih
    have p := bsCount_pow (7 * m + 6)
    rw [show 7 * m + 6 + 7 = 7 * (m + 1) + 6 by omega] at p
    show -2 ^ (7 * (m + 1) + 6) ≤ i ∧ i < 2 ^ (7 * (m + 1) + 6)
    rw [p]
    omega

/-- It is an encoding when the width allows the length and the length holds the value. -/
theorem bsCount_valid (k : Nat) : ∀ (N : Nat) (i : Int), -2 ^ (N - 1) ≤ i → i < 2 ^ (N - 1) →
    BsCountFits k i → 7 * k < N → Statements.Bs N (bsCountEnc k i) i := by
  induction k with
  | zero =>
    intro N i h1 h2 hf _
    rw [bsCount_fits_zero] at hf
    by_cases h0 : 0 ≤ i
    · have hp : ((2 ^ (N - 1) : Nat) : Int) = 2 ^ (N - 1) := by simp
      have h := Statements.Bs.pos (N := N) (n := (i % 2 ^ 7).toNat) (by omega) (by omega)
      have e : (((i % 2 ^ 7).toNat : Nat) : Int) = i := by omega
      rw [e] at h
      exact h
    · have h := Statements.Bs.neg (N := N) (n := (i % 2 ^ 7).toNat) (by omega) (by omega) (by omega)
      have e : (((i % 2 ^ 7).toNat : Nat) : Int) - 2 ^ 7 = i := by omega
      rw [e] at h
      exact h
  | succ k ih =>
    intro N i h1 h2 hf hN
    have p := bsCount_pow (N - 7 - 1)
    rw [show N - 7 - 1 + 7 = N - 1 by omega] at p
    rw [p] at h1 h2
    have h := Statements.Bs.more (N := N) (n := (i % 2 ^ 7).toNat + 2 ^ 7) (by omega) (by omega) (by omega)
      (ih (N - 7) (i / 2 ^ 7) (by omega) (by omega) ((bsCount_fits_div k i).2 hf) (by omega))
    have e : 2 ^ 7 * (i / 2 ^ 7) + ((((i % 2 ^ 7).toNat + 2 ^ 7 : Nat) : Int) - 2 ^ 7) = i := by omega
    rw [e] at h
    exact h

/-- Any encoding is the one of its own length. -/
theorem bsCount_form {N : Nat} {i : Int} {bs : List Nat} (h : Statements.Bs N bs i) : 0 < N →
    ∃ k, bs = bsCountEnc k i ∧ 7 * k < N ∧ BsCountFits k i := by
  induction h with
  | @pos N n h1 _ =>
    intro hN
    refine ⟨0, ?_, hN, (bsCount_fits_zero _).2 (by omega)⟩
    simp only [bsCountEnc]
    have e : ((n : Int) % 2 ^ 7).toNat = n := by omega
    rw [e]
  | @neg N n h1 h2 _ =>
    intro hN
    refine ⟨0, ?_, hN, (bsCount_fits_zero _).2 (by omega)⟩
    simp only [bsCountEnc]
    have e : (((n : Int) - 2 ^ 7) % 2 ^ 7).toNat = n := by omega
    rw [e]
  | @more N n bs i h1 h2 h3 _ ih =>
    intro _
    obtain ⟨k, e, hk, hf⟩ := ih (by omega)
    have d : (2 ^ 7 * i + ((n : Int) - 2 ^ 7)) / 2 ^ 7 = i := by omega
    have r : ((2 ^ 7 * i + ((n : Int) - 2 ^ 7)) % 2 ^ 7).toNat + 2 ^ 7 = n := by omega
    refine ⟨k + 1, ?_, by omega, ?_⟩
    · simp only [bsCountEnc]
      rw [d, r, e]
    · apply (bsCount_fits_div k _).1
      rw [d]; exact hf

/-- The encoder writes the encoding of the least length that holds the value. -/
theorem bsCount_encoder (f : Nat) : ∀ i : Int, i.natAbs ≤ f → ∃ k, Statements.encodeSAux f i = bsCountEnc k i ∧
    BsCountFits k i ∧ ∀ j, BsCountFits j i → k ≤ j := by
  induction f with
  | zero =>
    intro i hi
    exact ⟨0, rfl, (bsCount_fits_zero i).2 (by omega), fun j _ => Nat.zero_le j⟩
  | succ f ih =>
    intro i hi
    by_cases h : -2 ^ 6 ≤ i ∧ i < 2 ^ 6
    · refine ⟨0, ?_, (bsCount_fits_zero i).2 h, fun j _ => Nat.zero_le j⟩
      simp only [Statements.encodeSAux, if_pos h, bsCountEnc]
    · obtain ⟨k, e, h1, h2⟩ := ih (i / 2 ^ 7) (by omega)
      refine ⟨k + 1, ?_, (bsCount_fits_div k i).1 h1, ?_⟩
      · simp only [Statements.encodeSAux, if_neg h, bsCountEnc, e]
      · intro j hj
        cases j with
        | zero => exact absurd ((bsCount_fits_zero i).1 hj) h
        | succ j => exact Nat.succ_le_succ (h2 j ((bsCount_fits_div j i).2 hj))

theorem _root_.Statements.bs_count.solution : type_of% @Statements.bs_count := by
  intro N i hN h₁ h₂
  obtain ⟨k, e, h1, h2⟩ := bsCount_encoder i.natAbs i (Nat.le_refl _)
  refine ⟨(List.range ((N + 6) / 7 - k)).map (fun t => bsCountEnc (k + t) i), ?_, ?_, ?_⟩
  · unfold List.Nodup
    rw [List.pairwise_map]
    refine List.Pairwise.imp ?_ List.pairwise_lt_range
    intro a b hab he
    have hl := congrArg List.length he
    rw [bsCount_length, bsCount_length] at hl
    omega
  · intro bs
    rw [List.mem_map]
    constructor
    · rintro ⟨t, ht, rfl⟩
      rw [List.mem_range] at ht
      exact bsCount_valid _ _ _ h₁ h₂ (bsCount_fits_mono h1 (Nat.le_add_right k t)) (by omega)
    · intro h
      obtain ⟨j, ej, hj, hv⟩ := bsCount_form h hN
      have hkj := h2 j hv
      refine ⟨j - k, ?_, ?_⟩
      · rw [List.mem_range]; omega
      · show bsCountEnc (k + (j - k)) i = bs
        rw [ej, Nat.add_sub_cancel' hkj]
  · have hl : (Statements.encodeS i).length = k + 1 := by
      unfold Statements.encodeS
      rw [e, bsCount_length]
    rw [hl, List.length_map, List.length_range]
    omega
