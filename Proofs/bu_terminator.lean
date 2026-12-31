import Statements

theorem _root_.Statements.bu_terminator.solution : type_of% @Statements.bu_terminator := by
  intro N bs n h
  induction h with
  | @last N n h₁ h₂ => exact ⟨[], n, rfl, h₁, fun b hb => nomatch hb⟩
  | @more N n m bs h₁ h₂ h₃ h₄ ih =>
    obtain ⟨init, last, rfl, hl, hi⟩ := ih
    refine ⟨n :: init, last, rfl, hl, fun b hb => ?_⟩
    cases hb with
    | head => exact h₂
    | tail _ hb => exact hi b hb
