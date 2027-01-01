import Statements

theorem dsr_pow_pos (k : Nat) : (0 : Int) < 2 ^ k :=
  Int.pow_pos (by decide)

theorem dsr_pow_cast (k : Nat) : ((2 ^ k : Nat) : Int) = 2 ^ k := by
  rw [Int.natCast_pow]
  rfl

/-- Seven bits more at the bottom: also when `N - 7` is 1, where both sides are `2 ^ 7`. -/
theorem dsr_pow_step (N : Nat) (h : N > 7) : (2 : Int) ^ (N - 1) = 2 ^ (N - 7 - 1) * 128 := by
  have e : N - 1 = (N - 7 - 1) + 7 := by omega
  rw [e, Int.pow_add]
  rfl

/-- What the signed decoder returns is in the range of `N` signed bits. -/
theorem dsr_range (bs : List Nat) : ∀ (N : Nat) (rest : List Nat) (i : Int),
    Statements.decodeS N bs = some (i, rest) → -2 ^ (N - 1) ≤ i ∧ i < 2 ^ (N - 1) := by
  induction bs with
  | nil =>
    intro N rest i h
    simp [Statements.decodeS] at h
  | cons n tl ih =>
    intro N rest i h
    have hp := dsr_pow_pos (N - 1)
    have hc := dsr_pow_cast (N - 1)
    unfold Statements.decodeS at h
    rcases Nat.lt_or_ge n (2 ^ 6) with h6 | h6
    rw [if_pos h6] at h
    rcases Nat.lt_or_ge n (2 ^ (N - 1)) with hn | hn
    rw [if_pos hn] at h
    injection h with h
    injection h with h _
    generalize (2 : Int) ^ (N - 1) = p at *
    generalize (2 : Nat) ^ (N - 1) = q at *
    omega
    rw [if_neg (Nat.not_lt.mpr hn)] at h
    cases h
    rw [if_neg (Nat.not_lt.mpr h6)] at h
    rcases Nat.lt_or_ge n (2 ^ 7) with h7 | h7
    rw [if_pos h7] at h
    rcases Classical.em ((n : Int) ≥ 2 ^ 7 - 2 ^ (N - 1)) with hn | hn
    rw [if_pos hn] at h
    injection h with h
    injection h with h _
    generalize (2 : Int) ^ (N - 1) = p at *
    omega
    rw [if_neg hn] at h
    cases h
    rw [if_neg (Nat.not_lt.mpr h7)] at h
    rcases Classical.em (n < 2 ^ 8 ∧ N > 7) with hn | hn
    rw [if_pos hn] at h
    generalize hr : Statements.decodeS (N - 7) tl = r at h
    cases r with
    | none => cases h
    | some v =>
      have hv := ih (N - 7) v.snd v.fst hr
      injection h with h
      injection h with h _
      have h8 := hn.left
      rw [dsr_pow_step N hn.right]
      generalize (2 : Int) ^ (N - 7 - 1) = p at *
      omega
    rw [if_neg hn] at h
    cases h

/-- The powers of two of the statement, as casts of naturals. -/
theorem dsr_enc_pow_cast (k : Nat) : (2 : Int) ^ k = ((2 ^ k : Nat) : Int) := by
  simp

/-- The last byte: a value of seven signed bits that fits `N` bits is read back from its one byte. -/
theorem dsr_enc_last (N : Nat) (i : Int) (rest : List Nat) (h₁ : -2 ^ (N - 1) ≤ i) (h₂ : i < 2 ^ (N - 1))
    (h₃ : -64 ≤ i) (h₄ : i < 64) : Statements.decodeS N ((i % 2 ^ 7).toNat :: rest) = some (i, rest) := by
  rw [dsr_enc_pow_cast] at h₁ h₂
  unfold Statements.decodeS
  rw [dsr_enc_pow_cast (N - 1)]
  generalize 2 ^ (N - 1) = p at h₁ h₂
  by_cases h : 0 ≤ i
  · have e : (i % 2 ^ 7).toNat < 2 ^ 6 := by omega
    have e' : (i % 2 ^ 7).toNat < p := by omega
    have v : (((i % 2 ^ 7).toNat : Nat) : Int) = i := by omega
    rw [if_pos e, if_pos e', v]
  · have e : ¬ (i % 2 ^ 7).toNat < 2 ^ 6 := by omega
    have e' : (i % 2 ^ 7).toNat < 2 ^ 7 := by omega
    have e'' : (((i % 2 ^ 7).toNat : Nat) : Int) ≥ 2 ^ 7 - (p : Int) := by omega
    have v : (((i % 2 ^ 7).toNat : Nat) : Int) - 2 ^ 7 = i := by omega
    rw [if_neg e, if_pos e', if_pos e'', v]

/-- The encoder's loop, with any fuel of at least `i.natAbs`, at every width (0 included). -/
theorem dsr_enc_aux (fuel : Nat) : ∀ (N : Nat) (i : Int) (rest : List Nat), i.natAbs ≤ fuel →
    -2 ^ (N - 1) ≤ i → i < 2 ^ (N - 1) →
    Statements.decodeS N (Statements.encodeSAux fuel i ++ rest) = some (i, rest) := by
  induction fuel with
  | zero =>
    intro N i rest hf h₁ h₂
    exact dsr_enc_last N i rest h₁ h₂ (by omega) (by omega)
  | succ fuel ih =>
    intro N i rest hf h₁ h₂
    unfold Statements.encodeSAux
    by_cases hs : -2 ^ 6 ≤ i ∧ i < 2 ^ 6
    · rw [if_pos hs]
      exact dsr_enc_last N i rest h₁ h₂ (by omega) (by omega)
    · rw [if_neg hs]
      have hN7 : N > 7 := by
        rcases Nat.lt_or_ge 7 N with h | h
        · exact h
        · have hp : 2 ^ (N - 1) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
          rw [dsr_enc_pow_cast] at h₁ h₂
          omega
      have hp : 2 ^ (N - 1) = 2 ^ 7 * 2 ^ (N - 7 - 1) := by
        rw [← Nat.pow_add]
        congr 1
        omega
      have r : Statements.decodeS (N - 7) (Statements.encodeSAux fuel (i / 2 ^ 7) ++ rest)
          = some (i / 2 ^ 7, rest) := by
        rw [dsr_enc_pow_cast, hp] at h₁ h₂
        apply ih
        · omega
        · rw [dsr_enc_pow_cast (N - 7 - 1)]
          generalize 2 ^ (N - 7 - 1) = q at h₁ h₂
          omega
        · rw [dsr_enc_pow_cast (N - 7 - 1)]
          generalize 2 ^ (N - 7 - 1) = q at h₁ h₂
          omega
      have e₁ : ¬ (i % 2 ^ 7).toNat + 2 ^ 7 < 2 ^ 6 := by omega
      have e₂ : ¬ (i % 2 ^ 7).toNat + 2 ^ 7 < 2 ^ 7 := by omega
      have e₃ : (i % 2 ^ 7).toNat + 2 ^ 7 < 2 ^ 8 ∧ N > 7 := ⟨by omega, hN7⟩
      have v : 2 ^ 7 * (i / 2 ^ 7) + ((((i % 2 ^ 7).toNat + 2 ^ 7 : Nat) : Int) - 2 ^ 7) = i := by omega
      rw [List.cons_append]
      unfold Statements.decodeS
      rw [if_neg e₁, if_neg e₂, if_pos e₃, r]
      simp only [v]

theorem _root_.Statements.decode_s_reencode.solution : type_of% @Statements.decode_s_reencode := by
  intro N bs rest i h
  have hr := dsr_range bs N rest i h
  exact dsr_enc_aux i.natAbs N i rest (Nat.le_refl _) hr.left hr.right
