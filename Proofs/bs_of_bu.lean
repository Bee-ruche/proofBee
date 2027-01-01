import Statements

theorem bs_of_bu_aux (last : Nat) (hl : last < 2 ^ 6) {N : Nat} {l : List Nat} {n : Nat}
    (h : Statements.Bu N l n) :
    ∀ init : List Nat, l = init ++ [last] → Statements.Bs (N + 1) l (n : Int) := by
  induction h with
  | @last N n h₁ h₂ =>
    intro init e
    have e' : n = last := by
      cases init with
      | nil => simp at e; exact e
      | cons a t => simp at e
    subst e'
    exact Statements.Bs.pos hl h₂
  | @more N n m bs h₁ h₂ h₃ hb ih =>
    intro init e
    have hs : Statements.Bs (N + 1 - 7) bs (m : Int) := by
      have hN : N - 7 + 1 = N + 1 - 7 := by omega
      rw [← hN]
      cases init with
      | nil =>
        simp at e
        rw [e.right] at hb
        cases hb
      | cons a t =>
        simp at e
        exact ih t e.right
    have hv : ((2 ^ 7 * m + (n - 2 ^ 7) : Nat) : Int) = 2 ^ 7 * (m : Int) + ((n : Int) - 2 ^ 7) := by
      omega
    rw [hv]
    exact Statements.Bs.more h₁ h₂ (by omega) hs

theorem _root_.Statements.bs_of_bu.solution : type_of% @Statements.bs_of_bu := by
  intro N init last n h hl
  exact bs_of_bu_aux last hl h init rfl
