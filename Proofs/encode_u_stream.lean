import Statements

/-- With enough fuel on each side, an encoding at the front of a sequence determines its value and what follows. -/
theorem encodeUAux_append_inj (f : Nat) : ∀ (g a b : Nat) (r s : List Nat), a ≤ f → b ≤ g →
    Statements.encodeUAux f a ++ r = Statements.encodeUAux g b ++ s → a = b ∧ r = s := by
  induction f with
  | zero =>
    intro g a b r s ha hb h
    cases g with
    | zero =>
      simp only [Statements.encodeUAux, List.cons_append, List.nil_append, List.cons.injEq] at h
      exact h
    | succ g =>
      simp only [Statements.encodeUAux] at h
      split at h
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
        exact h
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
        have := h.1
        omega
  | succ f ih =>
    intro g a b r s ha hb h
    cases g with
    | zero =>
      simp only [Statements.encodeUAux] at h
      split at h
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
        exact h
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
        have := h.1
        omega
    | succ g =>
      simp only [Statements.encodeUAux] at h
      split at h
      · split at h
        · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
          exact h
        · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
          have := h.1
          omega
      · split at h
        · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
          have := h.1
          omega
        · simp only [List.cons_append, List.cons.injEq] at h
          have h1 := h.1
          have h2 := ih g (a / 2 ^ 7) (b / 2 ^ 7) r s (by omega) (by omega) h.2
          have h3 := h2.1
          exact ⟨by omega, h2.2⟩

/-- No encoding is empty. -/
theorem encodeU_ne_nil (n : Nat) : Statements.encodeU n ≠ [] := by
  unfold Statements.encodeU
  cases n with
  | zero => simp [Statements.encodeUAux]
  | succ n =>
    simp only [Statements.encodeUAux]
    split <;> simp

theorem _root_.Statements.encode_u_stream.solution : type_of% @Statements.encode_u_stream := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys with
    | nil => rfl
    | cons y ys =>
      simp only [List.flatMap_nil, List.flatMap_cons] at h
      exact absurd (List.append_eq_nil_iff.mp h.symm).1 (encodeU_ne_nil y)
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil =>
      simp only [List.flatMap_nil, List.flatMap_cons] at h
      exact absurd (List.append_eq_nil_iff.mp h).1 (encodeU_ne_nil x)
    | cons y ys =>
      simp only [List.flatMap_cons] at h
      have h2 := encodeUAux_append_inj x y x y _ _ (Nat.le_refl x) (Nat.le_refl y) h
      rw [h2.1, ih ys h2.2]
