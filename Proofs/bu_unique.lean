import Statements

theorem _root_.Statements.bu_unique.solution : type_of% @Statements.bu_unique := by
  intro N bs n m h₁ h₂
  induction h₁ generalizing m with
  | last hn _ =>
    cases h₂ with
    | last _ _ => rfl
    | more _ hge _ _ => omega
  | more _ hge _ _ ih =>
    cases h₂ with
    | last hn _ => omega
    | more _ _ _ h => rw [ih _ h]
