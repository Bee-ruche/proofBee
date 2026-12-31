import Statements

theorem _root_.Statements.two_dvd_consecutive.solution : type_of% @Statements.two_dvd_consecutive := by
  intro n
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  exact Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h) (Nat.dvd_mul_right n (n + 1))
  have h' : (n + 1) % 2 = 0 := by omega
  exact Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h') (Nat.dvd_mul_left (n + 1) n)
