import Statements

theorem _root_.Statements.odd_sq_mod_eight.solution : type_of% @Statements.odd_sq_mod_eight := by
  intro n h
  have h8 : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
  rcases h8 with h1 | h3 | h5 | h7
  all_goals simp [Nat.pow_mod, *]
