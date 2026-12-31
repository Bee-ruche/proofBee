import Statements

theorem _root_.Statements.bs8_malformed.solution : type_of% @Statements.bs8_malformed := by
  intro i
  constructor
  all_goals
    intro h
    cases h with
    | more _ _ _ h' =>
      cases h' with
      | pos h1 h2 => omega
      | neg h1 h2 h3 => omega
      | more h1 h2 h3 _ => omega
