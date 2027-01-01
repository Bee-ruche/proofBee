import Statements

/-- A value that fits the last byte is one byte, whatever the fuel. -/
theorem escFit (f : Nat) (i : Int) (h : -2 ^ 6 ≤ i ∧ i < 2 ^ 6) :
    Statements.encodeSAux f i = [(i % 2 ^ 7).toNat] := by
  cases f with
  | zero => rfl
  | succ f => simp only [Statements.encodeSAux, if_pos h]

/-- The complement, at any two fuels that are enough. -/
theorem escAux (f : Nat) : ∀ (g : Nat) (i : Int), i.natAbs ≤ f → (-i - 1).natAbs ≤ g →
    Statements.encodeSAux g (-i - 1) =
      (Statements.encodeSAux f i).map (fun b => b / 2 ^ 7 * 2 ^ 7 + (2 ^ 7 - 1 - b % 2 ^ 7)) := by
  induction f with
  | zero =>
    intro g i hf hg
    rw [escFit g (-i - 1) (by omega), escFit 0 i (by omega)]
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    omega
  | succ f ih =>
    intro g i hf hg
    by_cases h : -2 ^ 6 ≤ i ∧ i < 2 ^ 6
    · rw [escFit g (-i - 1) (by omega), escFit (f + 1) i h]
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
      omega
    · cases g with
      | zero => omega
      | succ g =>
        have h' : ¬ (-2 ^ 6 ≤ -i - 1 ∧ -i - 1 < 2 ^ 6) := by omega
        have hd : (-i - 1) / 2 ^ 7 = -(i / 2 ^ 7) - 1 := by omega
        simp only [Statements.encodeSAux, if_neg h, if_neg h', List.map_cons, List.cons.injEq]
        constructor
        · omega
        · rw [hd]
          exact ih g (i / 2 ^ 7) (by omega) (by omega)

theorem _root_.Statements.encode_s_complement.solution : type_of% @Statements.encode_s_complement := by
  intro i
  exact escAux i.natAbs (-i - 1).natAbs i (Nat.le_refl _) (Nat.le_refl _)
