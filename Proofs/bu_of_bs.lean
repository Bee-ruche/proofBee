import Statements

/-- A signed encoding of a value that is a natural number is an unsigned encoding of it. -/
theorem BuOfBs.aux {N : Nat} {bs : List Nat} {i : Int} (h : Statements.Bs N bs i) :
    ∀ n : Nat, i = (n : Int) → Statements.Bu N bs n := by
  induction h with
  | @pos N k h6 hN =>
    intro n hn
    have hk : k = n := by omega
    subst hk
    have hp : 2 ^ (N - 1) ≤ 2 ^ N := Nat.pow_le_pow_right (by decide) (Nat.sub_le N 1)
    exact Statements.Bu.last (by omega) (Nat.lt_of_lt_of_le hN hp)
  | @neg N k h6 h7 hN =>
    intro n hn
    omega
  | @more N k bs i h8 h7 hN _ ih =>
    intro n hn
    have hi : i = (i.toNat : Int) := by omega
    have hv : n = 2 ^ 7 * i.toNat + (k - 2 ^ 7) := by omega
    rw [hv]
    exact Statements.Bu.more h8 h7 hN (ih i.toNat hi)

theorem _root_.Statements.bu_of_bs.solution : type_of% @Statements.bu_of_bs := by
  intro N bs n h
  exact BuOfBs.aux h n rfl
