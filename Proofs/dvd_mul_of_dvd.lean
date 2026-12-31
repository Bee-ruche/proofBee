import Statements

theorem _root_.Statements.dvd_mul_of_dvd.solution : type_of% @Statements.dvd_mul_of_dvd := by
  intro a b c h
  exact Nat.dvd_mul_right_of_dvd h c
