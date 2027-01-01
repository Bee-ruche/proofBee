import Statements

/-- The loop on the largest value of `k + 1` bytes, for any fuel of at least `k`. -/
theorem encodeUAux_ones (k : Nat) : ∀ fuel : Nat, k ≤ fuel →
    Statements.encodeUAux fuel (2 ^ (7 * (k + 1)) - 1) = List.replicate k 0xFF ++ [0x7F] := by
  induction k with
  | zero =>
    intro fuel _
    cases fuel with
    | zero => rfl
    | succ f => rfl
  | succ k ih =>
    intro fuel hf
    cases fuel with
    | zero => exact absurd hf (Nat.not_succ_le_zero k)
    | succ f =>
      have hm : 7 * (k + 1) < 2 ^ (7 * (k + 1)) := Nat.lt_two_pow_self
      have hp : 2 ^ (7 * (k + 1 + 1)) = 2 ^ (7 * (k + 1)) * 128 :=
        Nat.pow_add 2 (7 * (k + 1)) 7
      have hi := ih f (Nat.le_of_succ_le_succ hf)
      rw [hp]
      generalize 2 ^ (7 * (k + 1)) = m at hm hi
      have hlt : ¬ (m * 128 - 1 < 2 ^ 7) := by omega
      have hq : (m * 128 - 1) / 2 ^ 7 = m - 1 := by omega
      have hr : (m * 128 - 1) % 2 ^ 7 + 2 ^ 7 = 0xFF := by omega
      rw [Statements.encodeUAux, if_neg hlt, hq, hr, hi]
      rfl

theorem _root_.Statements.encode_u_ones.solution : type_of% @Statements.encode_u_ones := by
  intro k
  have h : 7 * (k + 1) < 2 ^ (7 * (k + 1)) := Nat.lt_two_pow_self
  exact encodeUAux_ones k _ (by omega)
