import Statements

theorem _root_.Statements.bu_length.solution : type_of% @Statements.bu_length := by
  intro N bs n hN h
  induction h with
  | last _ _ =>
    simp only [List.length_cons, List.length_nil]
    omega
  | more _ _ hgt _ ih =>
    have hlen := ih (by omega)
    simp only [List.length_cons]
    omega
