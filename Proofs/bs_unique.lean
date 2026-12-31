import Statements

theorem _root_.Statements.bs_unique.solution : type_of% @Statements.bs_unique := by
  intro N M bs i j h₁ h₂
  induction h₁ generalizing M j with
  | pos h _ =>
    cases h₂ with
    | pos _ _ => rfl
    | neg _ _ _ => omega
    | more _ _ _ _ => omega
  | neg h h' _ =>
    cases h₂ with
    | pos _ _ => omega
    | neg _ _ _ => rfl
    | more _ _ _ _ => omega
  | more _ h _ _ ih =>
    cases h₂ with
    | pos _ _ => omega
    | neg _ _ _ => omega
    | more _ _ _ hb => rw [ih _ _ hb]
