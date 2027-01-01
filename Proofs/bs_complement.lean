import Statements

/-- A value equal to the one a derivation gives may stand in its place. -/
theorem bs_complement_cast {N : Nat} {bs : List Nat} {i j : Int} (h : Statements.Bs N bs i) (e : i = j) :
    Statements.Bs N bs j := by
  subst e
  exact h

theorem _root_.Statements.bs_complement.solution : type_of% @Statements.bs_complement := by
  intro N bs i h
  induction h with
  | @pos N n h1 h2 =>
    have e : n / 2 ^ 7 * 2 ^ 7 + (2 ^ 7 - 1 - n % 2 ^ 7) = 127 - n := by omega
    have p : ((2 ^ (N - 1) : Nat) : Int) = 2 ^ (N - 1) := Int.natCast_pow 2 (N - 1)
    rw [List.map_cons, List.map_nil, e]
    refine bs_complement_cast (Statements.Bs.neg (by omega) (by omega) ?_) (by omega)
    rw [← p]
    omega
  | @neg N n h1 h2 h3 =>
    have e : n / 2 ^ 7 * 2 ^ 7 + (2 ^ 7 - 1 - n % 2 ^ 7) = 127 - n := by omega
    have p : ((2 ^ (N - 1) : Nat) : Int) = 2 ^ (N - 1) := Int.natCast_pow 2 (N - 1)
    rw [← p] at h3
    rw [List.map_cons, List.map_nil, e]
    exact bs_complement_cast (Statements.Bs.pos (by omega) (by omega)) (by omega)
  | @more N n bs i h1 h2 h3 _ ih =>
    have e : n / 2 ^ 7 * 2 ^ 7 + (2 ^ 7 - 1 - n % 2 ^ 7) = 383 - n := by omega
    rw [List.map_cons, e]
    exact bs_complement_cast (Statements.Bs.more (by omega) (by omega) h3 ih) (by omega)
