import Statements

-- By induction on the derivation. A single byte is within the range by its side condition; for a longer encoding,
-- `2 ^ (N - 1) = 2 ^ (N - 7 - 1) * 2 ^ 7`, and the low seven bits add less than `2 ^ 7`.
theorem _root_.Statements.bs_value_range.solution : type_of% @Statements.bs_value_range := by
  intro N bs i h
  induction h with
  | @pos N n h1 h2 =>
    have h3 : (n : Int) < 2 ^ (N - 1) := by exact_mod_cast h2
    omega
  | @neg N n h1 h2 h3 =>
    have h4 : (0 : Int) < 2 ^ (N - 1) := Int.pow_pos (by decide)
    omega
  | @more N n bs i h1 h2 h3 _ ih =>
    have e : N - 1 = (N - 7 - 1) + 7 := by omega
    have p : (2 : Int) ^ (N - 1) = 2 ^ (N - 7 - 1) * 2 ^ 7 := by
      rw [e, Int.pow_add]
    rw [p]
    obtain ⟨l, u⟩ := ih
    generalize (2 : Int) ^ (N - 7 - 1) = q at l u
    omega
