import Statements

theorem _root_.Statements.bs_terminator.solution : type_of% @Statements.bs_terminator := by
  intro N bs i h
  induction h with
  | @pos N n h1 h2 =>
    refine ⟨[], n, rfl, by omega, ?_⟩
    intro b hb
    cases hb
  | @neg N n h1 h2 h3 =>
    refine ⟨[], n, rfl, h2, ?_⟩
    intro b hb
    cases hb
  | @more N n bs i h1 h2 h3 h4 ih =>
    obtain ⟨init, last, e, hl, hi⟩ := ih
    refine ⟨n :: init, last, by rw [e]; rfl, hl, ?_⟩
    intro b hb
    cases hb with
    | head => exact h2
    | tail _ hb => exact hi b hb
