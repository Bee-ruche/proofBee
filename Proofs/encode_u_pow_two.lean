import Statements

/-- The encoder on `2 ^ (7 * q + r)`, for any fuel that leaves room for the `q` continuation bytes. -/
theorem encodeUAux_pow_two (r : Nat) (hr : r < 7) : ∀ q fuel : Nat, q ≤ fuel →
    Statements.encodeUAux fuel (2 ^ (7 * q + r)) = List.replicate q 0x80 ++ [2 ^ r]
  | 0, 0, _ => by
    simp [Statements.encodeUAux]
  | 0, fuel + 1, _ => by
    have h : 2 ^ r < 2 ^ 7 := Nat.pow_lt_pow_right (by decide) hr
    rw [Nat.mul_zero, Nat.zero_add, Statements.encodeUAux, if_pos h]
    rfl
  | q + 1, 0, h => absurd h (Nat.not_succ_le_zero q)
  | q + 1, fuel + 1, h => by
    have e : 2 ^ (7 * (q + 1) + r) = 2 ^ (7 * q + r) * 2 ^ 7 := by
      rw [← Nat.pow_add]
      exact congrArg (fun x => 2 ^ x) (by omega)
    have p : 0 < 2 ^ (7 * q + r) := Nat.pow_pos (by decide)
    have n : ¬ 2 ^ (7 * q + r) * 2 ^ 7 < 2 ^ 7 := by omega
    rw [e, Statements.encodeUAux, if_neg n, Nat.mul_mod_left, Nat.mul_div_cancel _ (by decide),
      encodeUAux_pow_two r hr q fuel (Nat.le_of_succ_le_succ h)]
    rfl

theorem _root_.Statements.encode_u_pow_two.solution : type_of% @Statements.encode_u_pow_two := by
  intro k
  have f : k / 7 ≤ 2 ^ k := Nat.le_trans (Nat.div_le_self k 7) (Nat.le_of_lt Nat.lt_two_pow_self)
  have h := encodeUAux_pow_two (k % 7) (Nat.mod_lt k (by decide)) (k / 7) (2 ^ k) f
  rw [Nat.div_add_mod] at h
  exact h
