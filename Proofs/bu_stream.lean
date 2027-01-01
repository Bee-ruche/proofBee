import Statements

/-- Two unsigned encodings at the front of the same bytes are the same one, and so are the bytes after them. -/
theorem bu_cancel {N : Nat} {b : List Nat} {n : Nat} (hb : Statements.Bu N b n) :
    ∀ (M : Nat) (c : List Nat) (m : Nat) (r s : List Nat),
      Statements.Bu M c m → b ++ r = c ++ s → b = c ∧ r = s := by
  induction hb with
  | last h1 h2 =>
    intro M c m r s hc h
    cases hc with
    | last k1 k2 =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      exact ⟨by rw [h.left], h.right⟩
    | more k1 k2 k3 k4 =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      omega
  | more h1 h2 h3 h4 ih =>
    intro M c m r s hc h
    cases hc with
    | last k1 k2 =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      omega
    | more k1 k2 k3 k4 =>
      simp only [List.cons_append, List.cons.injEq] at h
      have e := ih _ _ _ _ _ k4 h.right
      exact ⟨by rw [h.left, e.left], e.right⟩

/-- No unsigned encoding is empty. -/
theorem bu_ne_nil {N n : Nat} {b : List Nat} (hb : Statements.Bu N b n) : b ≠ [] := by
  cases hb with
  | last h1 h2 => exact List.cons_ne_nil _ _
  | more h1 h2 h3 h4 => exact List.cons_ne_nil _ _

theorem _root_.Statements.bu_stream.solution : type_of% @Statements.bu_stream := by
  intro xs
  induction xs with
  | nil =>
    intro ys hx hy h
    cases ys with
    | nil => rfl
    | cons c ys =>
      obtain ⟨M, m, hc⟩ := hy c List.mem_cons_self
      rw [List.flatten_nil, List.flatten_cons] at h
      exact absurd (List.append_eq_nil_iff.mp h.symm).left (bu_ne_nil hc)
  | cons b xs ih =>
    intro ys hx hy h
    obtain ⟨N, n, hb⟩ := hx b List.mem_cons_self
    cases ys with
    | nil =>
      rw [List.flatten_nil, List.flatten_cons] at h
      exact absurd (List.append_eq_nil_iff.mp h).left (bu_ne_nil hb)
    | cons c ys =>
      obtain ⟨M, m, hc⟩ := hy c List.mem_cons_self
      rw [List.flatten_cons, List.flatten_cons] at h
      have e := bu_cancel hb M c m _ _ hc h
      have t := ih ys (fun z hz => hx z (List.mem_cons_of_mem _ hz))
        (fun z hz => hy z (List.mem_cons_of_mem _ hz)) e.right
      rw [e.left, t]
