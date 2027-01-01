import Statements

theorem bs_length_aux {N : Nat} {bs : List Nat} {i : Int} (h : Statements.Bs N bs i) :
    0 < N → bs.length ≤ (N + 6) / 7 := by
  induction h with
  | pos _ _ => intro hN; simp only [List.length_cons, List.length_nil]; omega
  | neg _ _ _ => intro hN; simp only [List.length_cons, List.length_nil]; omega
  | more _ _ h7 _ ih =>
    intro _
    have h1 := ih (by omega)
    simp only [List.length_cons]
    omega

theorem _root_.Statements.bi_length.solution : type_of% @Statements.bi_length := by
  intro N bs n hN h
  obtain ⟨i, hi, _⟩ := h
  exact bs_length_aux hi hN
