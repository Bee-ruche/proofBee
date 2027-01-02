import Statements

/-- An encoding at the front of a sequence of bytes is cut from it in one way only, whatever the two widths. -/
theorem bsStreamCancel {N : Nat} {b : List Nat} {i : Int} (hb : Statements.Bs N b i) :
    ∀ {M : Nat} {c : List Nat} {j : Int} {r s : List Nat},
      Statements.Bs M c j → b ++ r = c ++ s → b = c ∧ r = s := by
  induction hb with
  | pos h1 h2 =>
    intro M c j r s hc h
    cases hc with
    | pos k1 k2 => simp at h; simp [h]
    | neg k1 k2 k3 => simp at h; simp [h]
    | more k1 k2 k3 k4 => simp at h; omega
  | neg h1 h2 h3 =>
    intro M c j r s hc h
    cases hc with
    | pos k1 k2 => simp at h; simp [h]
    | neg k1 k2 k3 => simp at h; simp [h]
    | more k1 k2 k3 k4 => simp at h; omega
  | more h1 h2 h3 h4 ih =>
    intro M c j r s hc h
    cases hc with
    | pos k1 k2 => simp at h; omega
    | neg k1 k2 k3 => simp at h; omega
    | more k1 k2 k3 k4 =>
      simp only [List.cons_append, List.cons.injEq] at h
      have t := ih k4 h.2
      exact ⟨by rw [h.1, t.1], t.2⟩

/-- No encoding is empty. -/
theorem bsStreamNe {N : Nat} {b : List Nat} {i : Int} (hb : Statements.Bs N b i) : b ≠ [] := by
  cases hb <;> simp

theorem _root_.Statements.bs_stream.solution : type_of% @Statements.bs_stream := by
  intro xs
  induction xs with
  | nil =>
    intro ys hx hy h
    cases ys with
    | nil => rfl
    | cons y ys =>
      obtain ⟨N, i, hb⟩ := hy y (by simp)
      have hn := bsStreamNe hb
      simp at h
      exact absurd h.1 hn
  | cons x xs ih =>
    intro ys hx hy h
    obtain ⟨N, i, hb⟩ := hx x (by simp)
    cases ys with
    | nil =>
      have hn := bsStreamNe hb
      simp at h
      exact absurd h.1 hn
    | cons y ys =>
      obtain ⟨M, j, hc⟩ := hy y (by simp)
      simp only [List.flatten_cons] at h
      have t := bsStreamCancel hb hc h
      have u := ih ys (fun b m => hx b (List.mem_cons_of_mem _ m)) (fun b m => hy b (List.mem_cons_of_mem _ m)) t.2
      rw [t.1, u]
