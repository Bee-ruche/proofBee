import Statements

/-- One more byte: the two bounds of `n / 2 ^ 7` give those of `n`. -/
theorem uLength_bounds_step (n X : Nat) (hlt : n / 2 ^ 7 < X) (hge : X ≤ 128 * (n / 2 ^ 7)) :
    n < X * 2 ^ 7 ∧ (0 < n → X * 2 ^ 7 ≤ 128 * n) := by
  omega

/-- With enough fuel, a value is below `2 ^ 7` to the number of its bytes, and not below it divided by `2 ^ 7`. -/
theorem encodeUAux_length_bounds (fuel : Nat) : ∀ n : Nat, n ≤ fuel →
    n < 2 ^ (7 * (Statements.encodeUAux fuel n).length) ∧
    (0 < n → 2 ^ (7 * (Statements.encodeUAux fuel n).length) ≤ 128 * n) := by
  induction fuel with
  | zero =>
    intro n hn
    have h0 : n = 0 := by omega
    subst h0
    simp [Statements.encodeUAux]
  | succ fuel ih =>
    intro n hn
    by_cases h : n < 2 ^ 7
    · have e : Statements.encodeUAux (fuel + 1) n = [n] := by
        simp only [Statements.encodeUAux, if_pos h]
      rw [e]
      simp only [List.length_cons, List.length_nil]
      omega
    · have e : (Statements.encodeUAux (fuel + 1) n).length
          = (Statements.encodeUAux fuel (n / 2 ^ 7)).length + 1 := by
        simp only [Statements.encodeUAux, if_neg h, List.length_cons]
      obtain ⟨hlt, hge⟩ := ih (n / 2 ^ 7) (by omega)
      rw [e, Nat.mul_add, Nat.pow_add]
      exact uLength_bounds_step n _ hlt (hge (by omega))

/-- The exponents of two lower bounds and of the upper bound of the product, compared. -/
theorem uLength_mul_exponents (a b x y z : Nat) (hA : 2 ^ (7 * x) ≤ 128 * a) (hB : 2 ^ (7 * y) ≤ 128 * b)
    (hAB : a * b < 2 ^ (7 * z)) : x + y ≤ z + 1 := by
  have hm := Nat.mul_le_mul hA hB
  have e1 : 128 * a * (128 * b) = 2 ^ 14 * (a * b) := by
    rw [Nat.mul_mul_mul_comm]
  rw [e1] at hm
  have h2 : 2 ^ (7 * x + 7 * y) < 2 ^ (14 + 7 * z) := by
    rw [Nat.pow_add, Nat.pow_add 2 14]
    exact Nat.lt_of_le_of_lt hm (Nat.mul_lt_mul_of_pos_left hAB (by decide))
  have h3 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 h2
  omega

theorem _root_.Statements.encode_u_length_mul_ge.solution : type_of% @Statements.encode_u_length_mul_ge := by
  intro a b ha hb
  exact uLength_mul_exponents a b _ _ _
    ((encodeUAux_length_bounds a a (Nat.le_refl a)).2 ha)
    ((encodeUAux_length_bounds b b (Nat.le_refl b)).2 hb)
    (encodeUAux_length_bounds (a * b) (a * b) (Nat.le_refl (a * b))).1
