import Statements

/-- Any two fuels of at least `i.natAbs` give the same list. -/
theorem encodeSAux_fuel (f : Nat) : ∀ (g : Nat) (i : Int), i.natAbs ≤ f → i.natAbs ≤ g →
    Statements.encodeSAux f i = Statements.encodeSAux g i := by
  induction f with
  | zero =>
    intro g i hf hg
    have hi : -2 ^ 6 ≤ i ∧ i < 2 ^ 6 := by omega
    cases g with
    | zero => rfl
    | succ g => simp only [Statements.encodeSAux, if_pos hi]
  | succ f ih =>
    intro g i hf hg
    by_cases hi : -2 ^ 6 ≤ i ∧ i < 2 ^ 6
    · cases g with
      | zero => simp only [Statements.encodeSAux, if_pos hi]
      | succ g => simp only [Statements.encodeSAux, if_pos hi]
    · cases g with
      | zero => omega
      | succ g =>
        simp only [Statements.encodeSAux, if_neg hi]
        rw [ih g (i / 2 ^ 7) (by omega) (by omega)]

/-- The statement for the loop, for any fuel that bounds `i`. -/
theorem encodeSAux_drop (k : Nat) : ∀ (f : Nat) (i : Int), i.natAbs ≤ f →
    k < (Statements.encodeSAux f i).length →
    (Statements.encodeSAux f i).drop k = Statements.encodeS (i / 2 ^ (7 * k)) := by
  induction k with
  | zero =>
    intro f i hf _
    rw [Nat.mul_zero, Int.pow_zero, Int.ediv_one, List.drop_zero]
    exact encodeSAux_fuel f i.natAbs i hf (Nat.le_refl _)
  | succ k ih =>
    intro f i hf
    cases f with
    | zero =>
      intro h
      exact absurd (Nat.lt_of_succ_lt_succ h) (Nat.not_lt_zero k)
    | succ f =>
      by_cases hi : -2 ^ 6 ≤ i ∧ i < 2 ^ 6
      · rw [Statements.encodeSAux, if_pos hi]
        intro h
        exact absurd (Nat.lt_of_succ_lt_succ h) (Nat.not_lt_zero k)
      · rw [Statements.encodeSAux, if_neg hi]
        intro h
        have hd : i / 2 ^ (7 * (k + 1)) = i / 2 ^ 7 / 2 ^ (7 * k) := by
          rw [Int.ediv_ediv_of_nonneg (by decide), ← Int.pow_add, Nat.mul_add, Nat.mul_one, Nat.add_comm 7]
        rw [List.drop_succ_cons, hd]
        exact ih f (i / 2 ^ 7) (by omega) (Nat.lt_of_succ_lt_succ h)

theorem _root_.Statements.encode_s_drop.solution : type_of% @Statements.encode_s_drop := by
  intro i k h
  exact encodeSAux_drop k i.natAbs i (Nat.le_refl _) h
