import Statements

theorem _root_.Statements.bu_prefix_free.solution : type_of% @Statements.bu_prefix_free := by
  intro N M bs rest n m h₁ h₂
  induction h₁ generalizing M rest m with
  | last hlt _ =>
    rw [List.singleton_append] at h₂
    cases h₂ with
    | last _ _ => rfl
    | more _ hge _ _ => omega
  | @more _ _ _ tail _ hge _ _ ih =>
    rw [List.cons_append] at h₂
    generalize hl : tail ++ rest = l at h₂
    cases h₂ with
    | last hlt _ => omega
    | more _ _ _ h =>
      subst hl
      exact ih _ _ _ h
