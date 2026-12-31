import Statements

/-- Whatever its fuel, the encoder's loop writes no more bytes than an encoding of the same value holds. With too little
fuel it only stops earlier, so the fuel needs no hypothesis. -/
theorem encodeUAux_length_le {N : Nat} {bs : List Nat} {n : Nat} (h : Statements.Bu N bs n) :
    ∀ fuel : Nat, (Statements.encodeUAux fuel n).length ≤ bs.length := by
  induction h with
  | last hn _ =>
    intro fuel
    cases fuel with
    | zero => simp [Statements.encodeUAux]
    | succ f =>
      simp only [Statements.encodeUAux]
      rw [if_pos hn]
      exact Nat.le_refl _
  | @more N b m bs hb hb' _ _ ih =>
    intro fuel
    cases fuel with
    | zero => simp [Statements.encodeUAux]
    | succ f =>
      simp only [Statements.encodeUAux]
      split
      all_goals simp only [List.length_cons, List.length_nil]
      omega
      have hdiv : (2 ^ 7 * m + (b - 2 ^ 7)) / 2 ^ 7 = m := by omega
      rw [hdiv]
      exact Nat.succ_le_succ (ih f)

theorem _root_.Statements.encode_u_shortest.solution : type_of% @Statements.encode_u_shortest := by
  intro N bs n h
  exact encodeUAux_length_le h n
