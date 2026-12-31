import Statements

theorem _root_.Statements.bu_bytes.solution : type_of% @Statements.bu_bytes := by
  intro N bs n h
  induction h with
  | last h₁ h₂ =>
    intro b hb
    have e := List.mem_singleton.mp hb
    omega
  | more h₁ h₂ h₃ h₄ ih =>
    intro b hb
    rcases List.mem_cons.mp hb with e | e
    omega
    exact ih b e
