import Statements

open Statements in
/-- The first byte decides which rule applies: below `2^7` the encoding stops there, from `2^7` on it goes on. -/
theorem bs_prefix_free_aux {N : Nat} {bs : List Nat} {i : Int} (h₁ : Bs N bs i) :
    ∀ (M : Nat) (rest : List Nat) (j : Int), Bs M (bs ++ rest) j → rest = [] := by
  induction h₁ with
  | pos hn _ =>
    intro M rest j h₂
    rw [List.singleton_append] at h₂
    cases h₂ with
    | pos _ _ => rfl
    | neg _ _ _ => rfl
    | more _ hge _ _ => omega
  | neg _ hn _ =>
    intro M rest j h₂
    rw [List.singleton_append] at h₂
    cases h₂ with
    | pos _ _ => rfl
    | neg _ _ _ => rfl
    | more _ hge _ _ => omega
  | more _ hge _ _ ih =>
    intro M rest j h₂
    rw [List.cons_append] at h₂
    generalize hl : _ ++ rest = l at h₂
    cases h₂ with
    | pos hlt _ => omega
    | neg _ hlt _ => omega
    | more _ _ _ h => exact ih _ _ _ (hl ▸ h)

theorem _root_.Statements.bs_prefix_free.solution : type_of% @Statements.bs_prefix_free := by
  intro N M bs rest i j h₁ h₂
  exact bs_prefix_free_aux h₁ M rest j h₂
