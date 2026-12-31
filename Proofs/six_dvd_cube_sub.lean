import Statements

/-- `n * n + n` is even. -/
theorem sq_add_self_even (n : Nat) : Exists fun j => n * n + n = 2 * j := by
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    obtain ⟨j, hj⟩ := ih
    refine ⟨j + n + 1, ?_⟩
    have e : (n + 1) * (n + 1) = n * n + n + n + 1 := by
      rw [Nat.add_mul, Nat.mul_add]
      omega
    omega

/-- `n ^ 3` is `n` plus a multiple of 6: at each step the cube grows by `3 * (n * n + n) + 1`. -/
theorem cube_eq_add_six_mul (n : Nat) : Exists fun k => n ^ 3 = n + 6 * k := by
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨j, hj⟩ := sq_add_self_even n
    refine ⟨k + j, ?_⟩
    have c : n ^ 3 = n * n * n := by
      rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
    have e : (n + 1) ^ 3 = n * n * n + 3 * (n * n) + 3 * n + 1 := by
      rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      omega
    omega

theorem _root_.Statements.six_dvd_cube_sub.solution : type_of% @Statements.six_dvd_cube_sub := by
  intro n
  obtain ⟨k, hk⟩ := cube_eq_add_six_mul n
  exact ⟨k, by omega⟩
