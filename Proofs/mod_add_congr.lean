import Statements

theorem _root_.Statements.mod_add_congr.solution : type_of% @Statements.mod_add_congr := by
  intro a b c n h
  rw [Nat.add_mod a c n, Nat.add_mod b c n, h]
