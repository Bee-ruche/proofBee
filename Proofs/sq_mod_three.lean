import Statements

theorem _root_.Statements.sq_mod_three.solution : type_of% @Statements.sq_mod_three := by
  intro n
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rw [Nat.pow_mod]
  rcases h with h | h | h <;> rw [h] <;> decide
