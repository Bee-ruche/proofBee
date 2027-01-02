import Statements

/-- The encoder's loop writes at least one byte. -/
theorem encodeUAux_length_pos (g b : Nat) : 1 ≤ (Statements.encodeUAux g b).length := by
  cases g with
  | zero => simp [Statements.encodeUAux]
  | succ g =>
    unfold Statements.encodeUAux
    split <;> simp

/-- With enough fuel for the larger value, the loop's length never decreases with the value. -/
theorem encodeUAux_length_mono (f : Nat) : ∀ (g a b : Nat), a ≤ b → b ≤ g →
    (Statements.encodeUAux f a).length ≤ (Statements.encodeUAux g b).length := by
  induction f with
  | zero =>
    intro g a b _ _
    exact encodeUAux_length_pos g b
  | succ f ih =>
    intro g a b hab hbg
    by_cases ha : a < 2 ^ 7
    · have h : Statements.encodeUAux (f + 1) a = [a] := by
        simp only [Statements.encodeUAux, if_pos ha]
      rw [h]
      exact encodeUAux_length_pos g b
    · have hb : ¬ b < 2 ^ 7 := by omega
      cases g with
      | zero => omega
      | succ g =>
        have h := ih g (a / 2 ^ 7) (b / 2 ^ 7) (Nat.div_le_div_right hab) (by omega)
        simp only [Statements.encodeUAux, if_neg ha, if_neg hb, List.length_cons]
        omega

theorem _root_.Statements.encode_u_length_and.solution : type_of% @Statements.encode_u_length_and := by
  intro a b
  exact Nat.le_min.mpr
    ⟨encodeUAux_length_mono _ _ _ _ Nat.and_le_left (Nat.le_refl a),
     encodeUAux_length_mono _ _ _ _ Nat.and_le_right (Nat.le_refl b)⟩
