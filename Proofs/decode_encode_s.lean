import Statements

/-- The powers of two of the statement, as casts of naturals. -/
theorem des_pow_cast (k : Nat) : (2 : Int) ^ k = ((2 ^ k : Nat) : Int) := by
  simp

/-- The last byte: a value of seven signed bits that fits `N` bits is read back from its one byte. -/
theorem des_last (N : Nat) (i : Int) (rest : List Nat) (h₁ : -2 ^ (N - 1) ≤ i) (h₂ : i < 2 ^ (N - 1))
    (h₃ : -64 ≤ i) (h₄ : i < 64) : Statements.decodeS N ((i % 2 ^ 7).toNat :: rest) = some (i, rest) := by
  rw [des_pow_cast] at h₁ h₂
  unfold Statements.decodeS
  rw [des_pow_cast (N - 1)]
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

/-- The encoder's loop, with any fuel of at least `i.natAbs`. -/
theorem des_aux (fuel : Nat) : ∀ (N : Nat) (i : Int) (rest : List Nat), i.natAbs ≤ fuel → 0 < N →
    -2 ^ (N - 1) ≤ i → i < 2 ^ (N - 1) →
    Statements.decodeS N (Statements.encodeSAux fuel i ++ rest) = some (i, rest) := by
  induction fuel with
  | zero =>
    intro N i rest hf hN h₁ h₂
    exact des_last N i rest h₁ h₂ (by omega) (by omega)
  | succ fuel ih =>
    intro N i rest hf hN h₁ h₂
    unfold Statements.encodeSAux
    by_cases hs : -2 ^ 6 ≤ i ∧ i < 2 ^ 6
    · rw [if_pos hs]
      exact des_last N i rest h₁ h₂ (by omega) (by omega)
    · rw [if_neg hs]
      have hN7 : N > 7 := by
        rcases Nat.lt_or_ge 7 N with h | h
        · exact h
        · have hp : 2 ^ (N - 1) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
          rw [des_pow_cast] at h₁ h₂
          omega
      have hp : 2 ^ (N - 1) = 2 ^ 7 * 2 ^ (N - 7 - 1) := by
        rw [← Nat.pow_add]
        congr 1
        omega
      have r : Statements.decodeS (N - 7) (Statements.encodeSAux fuel (i / 2 ^ 7) ++ rest)
          = some (i / 2 ^ 7, rest) := by
        rw [des_pow_cast, hp] at h₁ h₂
        apply ih
        · omega
        · omega
        · rw [des_pow_cast (N - 7 - 1)]
          generalize 2 ^ (N - 7 - 1) = q at h₁ h₂
          omega
        · rw [des_pow_cast (N - 7 - 1)]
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

theorem _root_.Statements.decode_encode_s.solution : type_of% @Statements.decode_encode_s := by
  intro N i rest hN h₁ h₂
  exact des_aux i.natAbs N i rest (Nat.le_refl _) hN h₁ h₂
