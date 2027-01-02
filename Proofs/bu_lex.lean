import Statements

/-- Two lists of one length, each with one more element at its end: the order is the lists', then the last elements'. -/
theorem bu_lex_snoc (x y : Nat) : ∀ (l m : List Nat), l.length = m.length →
    (l ++ [x] < m ++ [y] ↔ l < m ∨ (l = m ∧ x < y)) := by
  intro l
  induction l with
  | nil =>
    intro m h
    cases m with
    | nil => simp [List.cons_lt_cons_iff]
    | cons c m => simp at h
  | cons d l ih =>
    intro m h
    cases m with
    | nil => simp at h
    | cons c m =>
      have h' : l.length = m.length := by simpa using h
      have e := ih m h'
      simp only [List.cons_append, List.cons_lt_cons_iff, List.cons.injEq]
      rw [e]
      grind

/-- An encoding has at least one byte. -/
theorem bu_lex_ne_nil {N a : Nat} (h : Statements.Bu N [] a) : False := by
  cases h

/-- The order and the equality of the values are those of the reversed bytes, proved together. -/
theorem bu_lex_both {N : Nat} {bs : List Nat} {a : Nat} (h₁ : Statements.Bu N bs a) :
    ∀ (M : Nat) (cs : List Nat) (b : Nat), Statements.Bu M cs b → bs.length = cs.length →
      (a < b ↔ bs.reverse < cs.reverse) ∧ (a = b ↔ bs.reverse = cs.reverse) := by
  induction h₁ with
  | last hn hN =>
    intro M cs b h₂ hl
    cases h₂ with
    | last hk hM => simp [List.cons_lt_cons_iff]
    | @more _ _ _ ds hk hk' hM h =>
      have hz : ds = [] := by
        cases ds with
        | nil => rfl
        | cons _ _ => simp at hl
      subst hz
      exact (bu_lex_ne_nil h).elim
  | @more _ n _ ds hn hn' hN h ih =>
    intro M cs b h₂ hl
    cases h₂ with
    | last hk hM =>
      have hz : ds = [] := by
        cases ds with
        | nil => rfl
        | cons _ _ => simp at hl
      subst hz
      exact (bu_lex_ne_nil h).elim
    | @more _ k _ _ hk hk' hM h' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      have ⟨i, j⟩ := ih _ _ _ h' hl
      simp only [List.reverse_cons]
      constructor
      · rw [bu_lex_snoc _ _ _ _ (by simpa using hl), ← i, ← j]
        omega
      · constructor
        · intro e
          have e₁ := j.mp (by omega)
          have e₂ : n = k := by omega
          rw [e₁, e₂]
        · intro e
          have e₁ := List.append_inj' e rfl
          have e₂ := j.mpr e₁.1
          have e₃ := List.cons.inj e₁.2
          omega

theorem _root_.Statements.bu_lex.solution : type_of% @Statements.bu_lex := by
  intro N M bs cs a b h₁ h₂ hl
  exact (bu_lex_both h₁ M cs b h₂ hl).1
