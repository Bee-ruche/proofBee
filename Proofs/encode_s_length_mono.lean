import Statements

theorem encSAux_length_pos (f : Nat) (i : Int) : 1 ≤ (Statements.encodeSAux f i).length := by
  cases f with
  | zero => simp [Statements.encodeSAux]
  | succ f =>
    unfold Statements.encodeSAux
    split <;> simp

/-- The encoder's loop keeps the order of lengths, whatever the two fuels, once each bounds its value. -/
theorem encSAux_length_mono (f : Nat) : ∀ (g : Nat) (i j : Int), 0 ≤ i → i ≤ j → i.natAbs ≤ f → j.natAbs ≤ g →
    (Statements.encodeSAux f i).length ≤ (Statements.encodeSAux g j).length := by
  induction f with
  | zero =>
    intro g i j _ _ _ _
    have h := encSAux_length_pos g j
    simp only [Statements.encodeSAux, List.length_singleton]
    exact h
  | succ f ih =>
    intro g i j h0 hij hf hg
    by_cases hi : i < 2 ^ 6
    · have h := encSAux_length_pos g j
      have hc : -2 ^ 6 ≤ i ∧ i < 2 ^ 6 := ⟨by omega, hi⟩
      rw [Statements.encodeSAux, if_pos hc]
      exact h
    · cases g with
      | zero => omega
      | succ g =>
        have hc : ¬ (-2 ^ 6 ≤ i ∧ i < 2 ^ 6) := by omega
        have hd : ¬ (-2 ^ 6 ≤ j ∧ j < 2 ^ 6) := by omega
        rw [Statements.encodeSAux, if_neg hc, Statements.encodeSAux, if_neg hd]
        have h := ih g (i / 2 ^ 7) (j / 2 ^ 7) (by omega) (by omega) (by omega) (by omega)
        simp only [List.length_cons]
        omega

theorem _root_.Statements.encode_s_length_mono.solution : type_of% @Statements.encode_s_length_mono := by
  intro i j h₁ h₂
  exact encSAux_length_mono i.natAbs j.natAbs i j h₁ h₂ (Nat.le_refl _) (Nat.le_refl _)
