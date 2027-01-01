import Statements

/-- One step of the signed encoder, given enough fuel: one last byte, or a byte and the encoding of the rest. -/
theorem encodeS_stream_step (f : Nat) (i : Int) (h : i.natAbs ≤ f) :
    ((-64 ≤ i ∧ i < 64) ∧ Statements.encodeSAux f i = [(i % 128).toNat]) ∨
    (Exists fun k => f = k + 1 ∧ (i / 128).natAbs ≤ k ∧
      Statements.encodeSAux f i = ((i % 128).toNat + 128) :: Statements.encodeSAux k (i / 128)) := by
  cases f with
  | zero => exact Or.inl ⟨by omega, rfl⟩
  | succ k =>
    rcases Classical.em (-2 ^ 6 ≤ i ∧ i < 2 ^ 6) with c | c
    exact Or.inl ⟨by omega, if_pos c⟩
    exact Or.inr ⟨k, rfl, by omega, if_neg c⟩

/-- An encoding at the front of a sequence determines its value and what follows it. -/
theorem encodeS_stream_cancel (f : Nat) : ∀ (g : Nat) (a b : Int) (r s : List Nat), a.natAbs ≤ f → b.natAbs ≤ g →
    Statements.encodeSAux f a ++ r = Statements.encodeSAux g b ++ s → a = b ∧ r = s := by
  induction f with
  | zero =>
    intro g a b r s ha hb h
    rcases encodeS_stream_step 0 a ha with ⟨ra, ea⟩ | ⟨k, hk, _, _⟩
    rcases encodeS_stream_step g b hb with ⟨rb, eb⟩ | ⟨m, _, _, eb⟩
    all_goals try omega
    all_goals
      rw [ea, eb] at h
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      have h1 := h.left
      first
      | exact ⟨by omega, h.right⟩
      | omega
  | succ f ih =>
    intro g a b r s ha hb h
    rcases encodeS_stream_step (f + 1) a ha with ⟨ra, ea⟩ | ⟨k, hk, ka, ea⟩ <;>
    rcases encodeS_stream_step g b hb with ⟨rb, eb⟩ | ⟨m, _, mb, eb⟩ <;>
    rw [ea, eb] at h <;>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h <;>
    have h1 := h.left
    exact ⟨by omega, h.right⟩
    omega
    omega
    have e : k = f := by omega
    subst e
    have q := ih m (a / 128) (b / 128) r s ka mb h.right
    have q1 := q.left
    exact ⟨by omega, q.right⟩

/-- No encoding is empty. -/
theorem encodeS_stream_ne_nil (i : Int) (r : List Nat) : Statements.encodeS i ++ r ≠ [] := by
  intro h
  unfold Statements.encodeS at h
  rcases encodeS_stream_step i.natAbs i (Nat.le_refl _) with ⟨_, e⟩ | ⟨k, _, _, e⟩ <;>
  rw [e] at h <;>
  simp at h

theorem _root_.Statements.encode_s_stream.solution : type_of% @Statements.encode_s_stream := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys with
    | nil => rfl
    | cons y ys =>
      rw [List.flatMap_nil, List.flatMap_cons] at h
      exact absurd h.symm (encodeS_stream_ne_nil y _)
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil =>
      rw [List.flatMap_nil, List.flatMap_cons] at h
      exact absurd h (encodeS_stream_ne_nil x _)
    | cons y ys =>
      rw [List.flatMap_cons, List.flatMap_cons] at h
      have q := encodeS_stream_cancel x.natAbs y.natAbs x y _ _ (Nat.le_refl _) (Nat.le_refl _) h
      rw [q.left, ih ys q.right]
