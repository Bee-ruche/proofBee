import Statements

theorem _root_.Statements.mod_mul_congr.solution : type_of% @Statements.mod_mul_congr := by
  intro a b c n h
  rw [Nat.mul_mod a c n, Nat.mul_mod b c n, h]
