import Statements

theorem bu_same_length_aux {N : Nat} {bs : List Nat} {n : Nat} (h₁ : Statements.Bu N bs n) :
    ∀ (M : Nat) (cs : List Nat) (k : Nat), Statements.Bu M cs k → n = k →
      bs.length = cs.length → bs = cs := by
  induction h₁ with
  | last _ _ =>
    intro M cs k h₂ hk hl
    cases h₂ with
    | last _ _ => rw [hk]
    | more _ _ _ h =>
      cases h with
      | last _ _ => simp at hl
      | more _ _ _ _ => simp at hl
  | @more _ b m _ hb hb' _ h ih =>
    intro M cs k h₂ hk hl
    cases h₂ with
    | last _ _ =>
      cases h with
      | last _ _ => simp at hl
      | more _ _ _ _ => simp at hl
    | @more _ c m' _ hc hc' _ h' =>
      have hl' := Nat.succ.inj hl
      have e := ih _ _ _ h' (by omega) hl'
      have e' : b = c := by omega
      rw [e, e']

theorem _root_.Statements.bu_same_length.solution : type_of% @Statements.bu_same_length := by
  intro N M bs cs n h₁ h₂ hl
  exact bu_same_length_aux h₁ M cs n h₂ rfl hl
