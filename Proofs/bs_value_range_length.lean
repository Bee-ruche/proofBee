import Statements

/-- One more low byte multiplies the bound `q` by `2 ^ 7`. -/
theorem bs_range_step {n : Nat} {i q : Int} (h1 : n < 2 ^ 8) (h2 : n ≥ 2 ^ 7) (lo : -q ≤ i) (hi : i < q) :
    -(q * 2 ^ 7) ≤ 2 ^ 7 * i + ((n : Int) - 2 ^ 7) ∧ 2 ^ 7 * i + ((n : Int) - 2 ^ 7) < q * 2 ^ 7 := by
  omega

/-- The bound, with the fact that an encoding is never empty carried along the induction. -/
theorem bs_value_range_length_aux {N : Nat} {bs : List Nat} {i : Int} (h : Statements.Bs N bs i) :
    1 ≤ bs.length ∧ -2 ^ (7 * bs.length - 1) ≤ i ∧ i < 2 ^ (7 * bs.length - 1) := by
  induction h with
  | pos h1 h2 =>
    simp only [List.length_cons, List.length_nil]
    omega
  | neg h1 h2 h3 =>
    simp only [List.length_cons, List.length_nil]
    omega
  | @more N n bs i h1 h2 h3 h4 ih =>
    obtain ⟨hl, lo, hi⟩ := ih
    have e : 7 * (n :: bs).length - 1 = (7 * bs.length - 1) + 7 := by
      simp only [List.length_cons]
      omega
    have p : (2 : Int) ^ ((7 * bs.length - 1) + 7) = 2 ^ (7 * bs.length - 1) * 2 ^ 7 := Int.pow_add ..
    rw [e, p]
    have r := bs_range_step h1 h2 lo hi
    refine ⟨?_, r.1, r.2⟩
    simp only [List.length_cons]
    omega

theorem _root_.Statements.bs_value_range_length.solution : type_of% @Statements.bs_value_range_length := by
  intro N bs i h
  exact (bs_value_range_length_aux h).2
