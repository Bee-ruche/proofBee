import Statements

/-- The encoding of `n` on `k + 1` bytes. -/
def buCountEnc : Nat → Nat → List Nat
  | 0, n => [n]
  | k + 1, n => (n % 2 ^ 7 + 2 ^ 7) :: buCountEnc k (n / 2 ^ 7)

theorem buCount_length (k : Nat) : ∀ n, (buCountEnc k n).length = k + 1 := by
  induction k with
  | zero => intro n; rfl
  | succ k ih => intro n; simp only [buCountEnc, List.length_cons, ih]

theorem buCount_div (n a : Nat) : n / 2 ^ 7 < 2 ^ a ↔ n < 2 ^ (a + 7) := by
  rw [Nat.div_lt_iff_lt_mul (by decide), ← Nat.pow_add]

/-- It is an encoding when the width allows the length and the length holds the value. -/
theorem buCount_valid (k : Nat) : ∀ N n, n < 2 ^ N → n < 2 ^ (7 * (k + 1)) → 7 * k < N →
    Statements.Bu N (buCountEnc k n) n := by
  induction k with
  | zero => intro N n h1 h2 _; exact Statements.Bu.last h2 h1
  | succ k ih =>
    intro N n h1 h2 h3
    have e : N = (N - 7) + 7 := by omega
    have h4 : n / 2 ^ 7 < 2 ^ (N - 7) := by
      rw [buCount_div, ← e]; exact h1
    have h5 : n / 2 ^ 7 < 2 ^ (7 * (k + 1)) := (buCount_div _ _).2 h2
    have h := Statements.Bu.more (N := N) (n := n % 2 ^ 7 + 2 ^ 7) (by omega) (by omega) (by omega)
      (ih (N - 7) (n / 2 ^ 7) h4 h5 (by omega))
    have e2 : 2 ^ 7 * (n / 2 ^ 7) + (n % 2 ^ 7 + 2 ^ 7 - 2 ^ 7) = n := by omega
    rw [e2] at h
    exact h

/-- Any encoding is the one of its own length. -/
theorem buCount_form {N n : Nat} {bs : List Nat} (h : Statements.Bu N bs n) : 0 < N →
    ∃ k, bs = buCountEnc k n ∧ 7 * k < N ∧ n < 2 ^ (7 * (k + 1)) := by
  induction h with
  | last h1 _ => intro hN; exact ⟨0, rfl, hN, h1⟩
  | @more N n m bs h1 h2 h3 _ ih =>
    intro _
    obtain ⟨k, e, hk, hm⟩ := ih (by omega)
    have d : (2 ^ 7 * m + (n - 2 ^ 7)) / 2 ^ 7 = m := by omega
    have r : (2 ^ 7 * m + (n - 2 ^ 7)) % 2 ^ 7 + 2 ^ 7 = n := by omega
    refine ⟨k + 1, ?_, by omega, ?_⟩
    · simp only [buCountEnc]
      rw [d, r, e]
    · apply (buCount_div _ (7 * (k + 1))).1
      rw [d]; exact hm

/-- The encoder writes the encoding of the least length that holds the value. -/
theorem buCount_encoder (f : Nat) : ∀ n, n ≤ f → ∃ k, Statements.encodeUAux f n = buCountEnc k n ∧
    n < 2 ^ (7 * (k + 1)) ∧ ∀ j, n < 2 ^ (7 * (j + 1)) → k ≤ j := by
  induction f with
  | zero =>
    intro n hn
    have e : n = 0 := by omega
    subst e
    exact ⟨0, rfl, by decide, fun j _ => Nat.zero_le j⟩
  | succ f ih =>
    intro n hn
    by_cases h : n < 2 ^ 7
    · refine ⟨0, ?_, h, fun j _ => Nat.zero_le j⟩
      simp only [Statements.encodeUAux, if_pos h, buCountEnc]
    · obtain ⟨k, e, h1, h2⟩ := ih (n / 2 ^ 7) (by omega)
      refine ⟨k + 1, ?_, (buCount_div _ (7 * (k + 1))).1 h1, ?_⟩
      · simp only [Statements.encodeUAux, if_neg h, buCountEnc, e]
      · intro j hj
        cases j with
        | zero => exact absurd hj h
        | succ j => exact Nat.succ_le_succ (h2 j ((buCount_div _ (7 * (j + 1))).2 hj))

theorem _root_.Statements.bu_count.solution : type_of% @Statements.bu_count := by
  intro N n hN hn
  obtain ⟨k, e, h1, h2⟩ := buCount_encoder n n (Nat.le_refl n)
  refine ⟨(List.range ((N + 6) / 7 - k)).map (fun i => buCountEnc (k + i) n), ?_, ?_, ?_⟩
  · unfold List.Nodup
    rw [List.pairwise_map]
    refine List.Pairwise.imp ?_ List.pairwise_lt_range
    intro a b hab he
    have hl := congrArg List.length he
    rw [buCount_length, buCount_length] at hl
    omega
  · intro bs
    rw [List.mem_map]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [List.mem_range] at hi
      refine buCount_valid _ _ _ hn ?_ (by omega)
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))
    · intro h
      obtain ⟨j, ej, hj, hv⟩ := buCount_form h hN
      have hkj := h2 j hv
      refine ⟨j - k, ?_, ?_⟩
      · rw [List.mem_range]; omega
      · show buCountEnc (k + (j - k)) n = bs
        rw [ej, Nat.add_sub_cancel' hkj]
  · have hl : (Statements.encodeU n).length = k + 1 := by
      unfold Statements.encodeU
      rw [e, buCount_length]
    rw [hl, List.length_map, List.length_range]
    omega
