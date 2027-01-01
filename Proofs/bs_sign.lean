import Statements

/-- The sign, for any sequence that ends with `last`: by induction on the derivation. A byte before the last adds
0 to 127 to 2^7 times the inner value, which keeps its sign. -/
theorem bs_sign_aux {N : Nat} {bs : List Nat} {i : Int} (h : Statements.Bs N bs i) :
    ∀ (init : List Nat) (last : Nat), bs = init ++ [last] → (i < 0 ↔ 2 ^ 6 ≤ last) := by
  induction h with
  | pos h1 h2 =>
    intro init last e
    cases init with
    | nil =>
      simp at e
      omega
    | cons b t => simp at e
  | neg h1 h2 h3 =>
    intro init last e
    cases init with
    | nil =>
      simp at e
      omega
    | cons b t => simp at e
  | more h1 h2 h3 hb ih =>
    intro init last e
    cases init with
    | nil =>
      simp at e
      rw [e.2] at hb
      cases hb
    | cons b t =>
      simp at e
      have k := ih t last e.2
      omega

theorem _root_.Statements.bs_sign.solution : type_of% @Statements.bs_sign := by
  intro N init last i h
  exact bs_sign_aux h init last rfl
