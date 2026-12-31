import Statements

theorem _root_.Statements.gcd_add_self.solution : type_of% @Statements.gcd_add_self := by
  intro a b
  exact Nat.gcd_self_add_right a b
