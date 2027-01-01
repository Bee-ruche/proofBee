import Statements

/-- An encoding has at least one byte, whatever the fuel. -/
theorem aux_length_pos (f n : Nat) : 1 ≤ (Statements.encodeUAux f n).length := by
  cases f with
  | zero => simp [Statements.encodeUAux]
  | succ f =>
    unfold Statements.encodeUAux
    split <;> simp

/-- The loop's length is monotone in the value, for any two fuels that are large enough. -/
theorem aux_length_mono (g : Nat) : ∀ f a b : Nat, a ≤ b → a ≤ f → b ≤ g →
    (Statements.encodeUAux f a).length ≤ (Statements.encodeUAux g b).length := by
  induction g with
  | zero =>
    intro f a b hab _ hb
    have ha : a = 0 := by omega
    subst ha
    cases f <;> simp [Statements.encodeUAux]
  | succ g ih =>
    intro f a b hab ha hb
    cases f with
    | zero => exact aux_length_pos (g + 1) b
    | succ f =>
      by_cases h : a < 2 ^ 7
      · have e : Statements.encodeUAux (f + 1) a = [a] := by
          rw [Statements.encodeUAux, if_pos h]
        rw [e]
        exact aux_length_pos (g + 1) b
      · have h' : ¬ b < 2 ^ 7 := by omega
        rw [Statements.encodeUAux, if_neg h, Statements.encodeUAux, if_neg h',
          List.length_cons, List.length_cons]
        exact Nat.succ_le_succ (ih f (a / 2 ^ 7) (b / 2 ^ 7) (by omega) (by omega) (by omega))

theorem _root_.Statements.encode_u_length_mono.solution : type_of% @Statements.encode_u_length_mono := by
  intro a b hab
  exact aux_length_mono b a a b hab (Nat.le_refl a) (Nat.le_refl b)
