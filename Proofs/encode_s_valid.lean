import Statements

/-- The powers of two of the statement, read as casts of natural numbers. -/
theorem encode_s_valid_cast (k : Nat) : ((2 ^ k : Nat) : Int) = 2 ^ k := by
  rw [Int.natCast_pow]
  rfl

/-- The short case: a value of seven signed bits is its own last byte. -/
theorem encode_s_valid_short (N : Nat) (i : Int) (h₁ : -2 ^ (N - 1) ≤ i) (h₂ : i < 2 ^ (N - 1))
    (l : -2 ^ 6 ≤ i) (u : i < 2 ^ 6) : Statements.Bs N [(i % 2 ^ 7).toNat] i := by
  have c := encode_s_valid_cast (N - 1)
  rcases Int.lt_or_le i 0 with h | h
  focus
    have b := @Statements.Bs.neg N (i % 2 ^ 7).toNat (by omega) (by omega) (by omega)
    have e : (((i % 2 ^ 7).toNat : Nat) : Int) - 2 ^ 7 = i := by omega
    rw [e] at b
    exact b
  focus
    have b := @Statements.Bs.pos N (i % 2 ^ 7).toNat (by omega) (by omega)
    have e : (((i % 2 ^ 7).toNat : Nat) : Int) = i := by omega
    rw [e] at b
    exact b

/-- The encoder's loop is valid as soon as its fuel bounds the value. -/
theorem encode_s_valid_aux (fuel : Nat) : ∀ (N : Nat) (i : Int), i.natAbs ≤ fuel → 0 < N →
    -2 ^ (N - 1) ≤ i → i < 2 ^ (N - 1) → Statements.Bs N (Statements.encodeSAux fuel i) i := by
  induction fuel with
  | zero =>
    intro N i hf _ h₁ h₂
    unfold Statements.encodeSAux
    exact encode_s_valid_short N i h₁ h₂ (by omega) (by omega)
  | succ fuel ih =>
    intro N i hf hN h₁ h₂
    unfold Statements.encodeSAux
    rcases Classical.em (-2 ^ 6 ≤ i ∧ i < 2 ^ 6) with h | h
    focus
      rw [if_pos h]
      exact encode_s_valid_short N i h₁ h₂ h.left h.right
    focus
      rw [if_neg h]
      have c := encode_s_valid_cast (N - 1)
      have c' := encode_s_valid_cast (N - 7 - 1)
      have big : N > 7 := by
        rcases Nat.lt_or_ge 7 N with g | g
        focus
          exact g
        focus
          have p : 2 ^ (N - 1) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
          omega
      have p : 2 ^ (N - 1) = 2 ^ (N - 7 - 1) * 2 ^ 7 := by
        rw [← Nat.pow_add]
        exact congrArg (fun k => 2 ^ k) (by omega)
      have r := ih (N - 7) (i / 2 ^ 7) (by omega) (by omega) (by omega) (by omega)
      have b := @Statements.Bs.more N ((i % 2 ^ 7).toNat + 2 ^ 7) _ _ (by omega) (by omega) big r
      have e : 2 ^ 7 * (i / 2 ^ 7) + ((((i % 2 ^ 7).toNat + 2 ^ 7 : Nat) : Int) - 2 ^ 7) = i := by omega
      rw [e] at b
      exact b

theorem _root_.Statements.encode_s_valid.solution : type_of% @Statements.encode_s_valid := by
  intro N i hN h₁ h₂
  exact encode_s_valid_aux i.natAbs N i (Nat.le_refl _) hN h₁ h₂
