import Statements

/-- Appending one element to each of two lists of one length: the lists decide, and the last elements break a tie. -/
theorem bsLex_snoc (l m : List Nat) (x y : Nat) (h : l.length = m.length) :
    l ++ [x] < m ++ [y] ↔ l < m ∨ (l = m ∧ x < y) := by
  induction l generalizing m with
  | nil =>
    cases m with
    | nil => simp [List.cons_lt_cons_iff]
    | cons b m => simp at h
  | cons a l ih =>
    cases m with
    | nil => simp at h
    | cons b m =>
      have h' : l.length = m.length := by simpa using h
      have := ih m h'
      simp only [List.cons_append, List.cons_lt_cons_iff, this, List.cons.injEq]
      grind

theorem bsLex_length_pos {N : Nat} {bs : List Nat} {i : Int} (h : Statements.Bs N bs i) : 0 < bs.length := by
  cases h <;> simp

/-- The order and the equality of the values, together, by induction on the first encoding. -/
theorem bsLex_both {N : Nat} {bs : List Nat} {i : Int} (h₁ : Statements.Bs N bs i) :
    ∀ (M : Nat) (cs : List Nat) (j : Int), Statements.Bs M cs j → bs.length = cs.length → (i < 0 ↔ j < 0) →
      (i < j ↔ bs.reverse < cs.reverse) ∧ (i = j ↔ bs.reverse = cs.reverse) := by
  induction h₁ with
  | pos hn _ =>
    intro M cs j h₂ hl hs
    cases h₂ with
    | pos hm _ =>
      simp [List.cons_lt_cons_iff]
      omega
    | neg hm hm' _ => omega
    | more _ _ _ h =>
      have := bsLex_length_pos h
      simp only [List.length_cons, List.length_nil] at hl
      omega
  | neg hn hn' _ =>
    intro M cs j h₂ hl hs
    cases h₂ with
    | pos hm _ => omega
    | neg hm hm' _ =>
      simp [List.cons_lt_cons_iff]
      omega
    | more _ _ _ h =>
      have := bsLex_length_pos h
      simp only [List.length_cons, List.length_nil] at hl
      omega
  | more hn hn' _ h ih =>
    intro M cs j h₂ hl hs
    cases h₂ with
    | pos hm _ =>
      have := bsLex_length_pos h
      simp only [List.length_cons, List.length_nil] at hl
      omega
    | neg hm hm' _ =>
      have := bsLex_length_pos h
      simp only [List.length_cons, List.length_nil] at hl
      omega
    | more hm hm' _ h' =>
      have hl' := Nat.succ.inj hl
      have ⟨h1, h2⟩ := ih _ _ _ h' hl' (by omega)
      rw [List.reverse_cons, List.reverse_cons, bsLex_snoc _ _ _ _ (by simpa using hl'), ← h1, ← h2]
      refine ⟨by omega, ?_⟩
      constructor
      · intro e
        have e1 := h2.mp (by omega)
        have e2 := e
        rw [e1]
        congr 2
        omega
      · intro e
        have e1 := List.append_inj' e rfl
        have e2 := h2.mpr e1.1
        have e3 := e1.2
        simp at e3
        omega

theorem _root_.Statements.bs_lex.solution : type_of% @Statements.bs_lex := by
  intro N M bs cs i j h₁ h₂ hl hs
  exact (bsLex_both h₁ M cs j h₂ hl hs).1
