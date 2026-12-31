import Statements

/-- The encoder's loop, whatever its fuel, writes no more bytes than any encoding of the same value. -/
theorem encodeSAux_length_le {N : Nat} {bs : List Nat} {i : Int} (h : Statements.Bs N bs i) :
    ∀ fuel : Nat, (Statements.encodeSAux fuel i).length ≤ bs.length := by
  induction h with
  | @pos N n h1 h2 =>
    intro fuel
    cases fuel with
    | zero => exact Nat.le_refl 1
    | succ f =>
      have hc : -2 ^ 6 ≤ (n : Int) ∧ (n : Int) < 2 ^ 6 := by omega
      rw [Statements.encodeSAux, if_pos hc]
      exact Nat.le_refl 1
  | @neg N n h1 h2 h3 =>
    intro fuel
    cases fuel with
    | zero => exact Nat.le_refl 1
    | succ f =>
      have hc : -2 ^ 6 ≤ (n : Int) - 2 ^ 7 ∧ (n : Int) - 2 ^ 7 < 2 ^ 6 := by omega
      rw [Statements.encodeSAux, if_pos hc]
      exact Nat.le_refl 1
  | @more N n bs i h1 h2 h3 h4 ih =>
    intro fuel
    cases fuel with
    | zero => exact Nat.succ_le_succ (Nat.zero_le _)
    | succ f =>
      have hd : (2 ^ 7 * i + ((n : Int) - 2 ^ 7)) / 2 ^ 7 = i := by omega
      rw [Statements.encodeSAux]
      split
      exact Nat.succ_le_succ (Nat.zero_le _)
      rw [hd]
      exact Nat.succ_le_succ (ih f)

theorem _root_.Statements.encode_s_shortest.solution : type_of% @Statements.encode_s_shortest := by
  intro N bs i h
  exact encodeSAux_length_le h i.natAbs
