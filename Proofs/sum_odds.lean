import Statements

theorem _root_.Statements.sum_odds.solution : type_of% @Statements.sum_odds := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih =>
    have h : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
      rw [Nat.add_mul, Nat.mul_add]
      omega
    rw [List.range_succ, List.map_append, List.sum_append, ih, h]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
