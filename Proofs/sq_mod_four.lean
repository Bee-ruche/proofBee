import Statements

theorem _root_.Statements.sq_mod_four.solution : type_of% @Statements.sq_mod_four := by
  intro n
  have h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rw [Nat.pow_mod]
  rcases h with h | h | h | h <;> rw [h] <;> decide
