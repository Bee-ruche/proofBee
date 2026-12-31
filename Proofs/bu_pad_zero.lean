import Statements

theorem bu_cons_cases {N n : Nat} {l : List Nat} (h : Statements.Bu N l n) :
    ∀ (a : Nat) (bs : List Nat), l = a :: bs →
      (bs = [] ∧ n = a ∧ a < 2 ^ 7) ∨
      (a < 2 ^ 8 ∧ a ≥ 2 ^ 7 ∧ N > 7 ∧
        Exists fun m => Statements.Bu (N - 7) bs m ∧ n = 2 ^ 7 * m + (a - 2 ^ 7)) := by
  cases h with
  | last h₁ h₂ =>
    intro a bs e
    injection e with e₁ e₂
    subst e₁
    exact Or.inl ⟨e₂.symm, rfl, h₁⟩
  | more h₁ h₂ h₃ h₄ =>
    intro a bs e
    injection e with e₁ e₂
    subst e₁
    subst e₂
    exact Or.inr ⟨h₁, h₂, h₃, _, h₄, rfl⟩

theorem bu_nil_false {N n : Nat} {l : List Nat} (h : Statements.Bu N l n) : l = [] → False := by
  cases h with
  | last h₁ h₂ => intro e; injection e
  | more h₁ h₂ h₃ h₄ => intro e; injection e

theorem bu_pad_zero_aux (init : List Nat) : ∀ (N last n : Nat),
    Statements.Bu N (init ++ [last]) n → 7 * (init.length + 1) < N →
      Statements.Bu N (init ++ [last + 2 ^ 7, 0]) n := by
  induction init with
  | nil =>
    intro N last n h room
    have hN : N > 7 := by simp at room; omega
    rcases bu_cons_cases h last [] rfl with ⟨_, e, hl⟩ | ⟨_, _, _, m, hm, _⟩
    have h0 : Statements.Bu (N - 7) [0] 0 :=
      Statements.Bu.last (by omega) (Nat.pow_pos (by omega))
    have key := Statements.Bu.more (n := last + 2 ^ 7) (by omega) (by omega) hN h0
    have e' : 2 ^ 7 * 0 + (last + 2 ^ 7 - 2 ^ 7) = n := by omega
    rw [e'] at key
    exact key
    exact (bu_nil_false hm rfl).elim
  | cons a init ih =>
    intro N last n h room
    have room' : 7 * (init.length + 1) < N - 7 := by
      rw [List.length_cons] at room; omega
    rcases bu_cons_cases h a (init ++ [last]) rfl with ⟨e, _, _⟩ | ⟨h₁, h₂, h₃, m, hm, e⟩
    exact absurd e (by simp)
    rw [e]
    exact Statements.Bu.more h₁ h₂ h₃ (ih (N - 7) last m hm room')

theorem _root_.Statements.bu_pad_zero.solution : type_of% @Statements.bu_pad_zero := by
  intro N init last n h room
  exact bu_pad_zero_aux init N last n h room
