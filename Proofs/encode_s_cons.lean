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

theorem _root_.Statements.encode_s_cons.solution : type_of% @Statements.encode_s_cons := by
  intro i h
  have hi : ¬(-2 ^ 6 ≤ i ∧ i < 2 ^ 6) := by omega
  unfold Statements.encodeS
  generalize hk : i.natAbs = k
  cases k with
  | zero => omega
  | succ k =>
    simp only [Statements.encodeSAux, if_neg hi]
    rw [encodeSAux_fuel k (i / 2 ^ 7).natAbs (i / 2 ^ 7) (by omega) (Nat.le_refl _)]
