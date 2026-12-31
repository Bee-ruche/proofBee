import Statements

theorem _root_.Statements.bs_length.solution : type_of% @Statements.bs_length := by
  intro N bs i hN h
  induction h with
  | pos h1 h2 =>
    simp only [List.length_cons, List.length_nil]
    omega
  | neg h1 h2 h3 =>
    simp only [List.length_cons, List.length_nil]
    omega
  | more h1 h2 h3 h4 ih =>
    have := ih (by omega)
    simp only [List.length_cons]
    omega
