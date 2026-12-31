import Statements

theorem _root_.Statements.pow_ten_mod_nine.solution : type_of% @Statements.pow_ten_mod_nine := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
