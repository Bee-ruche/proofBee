import Statements

theorem _root_.Statements.bu_value_digits.solution : type_of% @Statements.bu_value_digits := by
  intro N bs n h
  induction h with
  | last h7 _ =>
    simp only [List.foldr_cons, List.foldr_nil]
    omega
  | more h8 h7 _ _ ih =>
    simp only [List.foldr_cons]
    rw [← ih]
    omega
