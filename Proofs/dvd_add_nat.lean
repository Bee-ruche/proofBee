import Statements

theorem _root_.Statements.dvd_add_nat.solution : type_of% @Statements.dvd_add_nat := by
  intro a b c h₁ h₂
  exact Nat.dvd_add h₁ h₂
