import Statements

theorem _root_.Statements.bs_bytes.solution : type_of% @Statements.bs_bytes := by
  intro N bs i h
  induction h with
  | pos h₁ h₂ =>
    intro b hb
    have hb := List.mem_singleton.mp hb
    omega
  | neg h₁ h₂ h₃ =>
    intro b hb
    have hb := List.mem_singleton.mp hb
    omega
  | more h₁ h₂ h₃ h₄ ih =>
    intro b hb
    cases List.mem_cons.mp hb with
    | inl hb => omega
    | inr hb => exact ih b hb
