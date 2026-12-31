import Statements

theorem _root_.Statements.three_dvd_three_consecutive.solution : type_of% @Statements.three_dvd_three_consecutive := by
  intro n
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  apply Nat.dvd_of_mod_eq_zero
  rcases h with h | h | h
  · simp [Nat.mul_mod, h]
  · have h2 : (n + 2) % 3 = 0 := by omega
    simp [Nat.mul_mod, h2]
  · have h1 : (n + 1) % 3 = 0 := by omega
    simp [Nat.mul_mod, h1]
