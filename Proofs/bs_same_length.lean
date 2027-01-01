import Statements

/-- The statement with the two values apart and an equation between them, as the induction needs it. -/
theorem bsSameLengthAux {N : Nat} {bs : List Nat} {i : Int} (h₁ : Statements.Bs N bs i) :
    ∀ (M : Nat) (cs : List Nat) (j : Int), Statements.Bs M cs j → i = j → bs.length = cs.length → bs = cs := by
  induction h₁ with
  | pos a b =>
    intro M cs j h₂ hij hl
    cases h₂ with
    | pos c d =>
      refine congrArg (fun x => [x]) ?_
      omega
    | neg c d e => exfalso; omega
    | more c d e f => cases f <;> simp at hl
  | neg a b c =>
    intro M cs j h₂ hij hl
    cases h₂ with
    | pos d e => exfalso; omega
    | neg d e f =>
      refine congrArg (fun x => [x]) ?_
      omega
    | more d e f g => cases g <;> simp at hl
  | more a b c d ih =>
    intro M cs j h₂ hij hl
    cases h₂ with
    | pos e f => cases d <;> simp at hl
    | neg e f g => cases d <;> simp at hl
    | more e f g k =>
      have hs := ih _ _ _ k (by omega) (Nat.succ.inj hl)
      rw [hs]
      refine congrArg (fun x => x :: _) ?_
      omega

theorem _root_.Statements.bs_same_length.solution : type_of% @Statements.bs_same_length := by
  intro N M bs cs i h₁ h₂ hl
  exact bsSameLengthAux h₁ M cs i h₂ rfl hl
