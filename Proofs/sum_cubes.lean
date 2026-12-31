import Statements

/-- The step of the induction: both sides expanded, products put in one order, then linear arithmetic. -/
theorem sumCubesStep (n s : Nat) (h : 4 * s = (n * (n + 1)) * (n * (n + 1))) :
    4 * (s + (n + 1) * (n + 1) * (n + 1)) = ((n + 1) * (n + 1 + 1)) * ((n + 1) * (n + 1 + 1)) := by
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_assoc] at h
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_assoc]
  omega

theorem _root_.Statements.sum_cubes.solution : type_of% @Statements.sum_cubes := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    exact sumCubesStep n _ ih
