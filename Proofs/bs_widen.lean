import Statements

theorem _root_.Statements.bs_widen.solution : type_of% @Statements.bs_widen := by
  intro N M bs i h
  induction h generalizing M with
  | pos h1 h2 =>
    intro hNM
    exact Statements.Bs.pos h1
      (Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right hNM 1)))
  | @neg N n h1 h2 h3 =>
    intro hNM
    have hp : 2 ^ (N - 1) ≤ 2 ^ (M - 1) :=
      Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right hNM 1)
    have hz : (2 : Int) ^ (N - 1) ≤ (2 : Int) ^ (M - 1) := by
      have hc := Int.ofNat_le.mpr hp
      rw [Int.natCast_pow, Int.natCast_pow] at hc
      exact hc
    exact Statements.Bs.neg h1 h2 (Int.le_trans (Int.sub_le_sub_left hz _) h3)
  | more h1 h2 h3 _ ih =>
    intro hNM
    exact Statements.Bs.more h1 h2 (Nat.lt_of_lt_of_le h3 hNM) (ih _ (Nat.sub_le_sub_right hNM 7))
