import Statements

theorem _root_.Statements.sum_first_n.solution : type_of% @Statements.sum_first_n := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.sum_append, Nat.mul_add, ih, List.sum_singleton, ← Nat.add_mul,
      Nat.mul_comm]
