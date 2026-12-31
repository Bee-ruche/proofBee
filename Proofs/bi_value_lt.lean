import Statements

/-- The powers of two of the naturals, seen in the integers. -/
theorem bvl_cast_pow (k : Nat) : ((2 ^ k : Nat) : Int) = (2 : Int) ^ k := by
  exact Int.natCast_pow 2 k

/-- A signed encoding at a width `N` gives a value of the range of `sN(N)`. -/
theorem bvl_range (N : Nat) (bs : List Nat) (i : Int) (h : Statements.Bs N bs i) :
    -(2 : Int) ^ (N - 1) ≤ i ∧ i < (2 : Int) ^ (N - 1) := by
  induction h with
  | @pos N n h1 h2 =>
    have e := bvl_cast_pow (N - 1)
    generalize (2 : Int) ^ (N - 1) = p at *
    generalize (2 : Nat) ^ (N - 1) = q at *
    omega
  | @neg N n h1 h2 h3 =>
    have e := bvl_cast_pow (N - 1)
    have q0 : 0 < (2 : Nat) ^ (N - 1) := Nat.two_pow_pos (N - 1)
    generalize (2 : Int) ^ (N - 1) = p at *
    generalize (2 : Nat) ^ (N - 1) = q at *
    omega
  | @more N n bs i h1 h2 h3 h4 ih =>
    have e : (2 : Int) ^ (N - 1) = 2 ^ 7 * 2 ^ (N - 7 - 1) := by
      rw [← Int.pow_add]
      have : N - 1 = 7 + (N - 7 - 1) := by omega
      rw [← this]
    rw [e]
    generalize (2 : Int) ^ (N - 7 - 1) = p at *
    omega

theorem _root_.Statements.bi_value_lt.solution : type_of% @Statements.bi_value_lt := by
  intro N bs n h
  rcases h with ⟨i, hb, hn⟩
  have r := bvl_range N bs i hb
  have e := bvl_cast_pow N
  have b : (2 : Int) ^ (N - 1) ≤ 2 ^ N := by
    rw [← bvl_cast_pow, ← bvl_cast_pow]
    exact Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) (Nat.sub_le N 1))
  have q0 : 0 < (2 : Nat) ^ N := Nat.two_pow_pos N
  subst hn
  unfold Statements.invSigned
  generalize (2 : Int) ^ (N - 1) = p at *
  generalize (2 : Int) ^ N = P at *
  generalize (2 : Nat) ^ N = Q at *
  split <;> omega
