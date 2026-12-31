import Statements

theorem _root_.Statements.bu_value_lt.solution : type_of% @Statements.bu_value_lt := by
  intro N bs n h
  induction h with
  | last _ h2 => exact h2
  | @more N n m bs h1 h2 h3 _ ih =>
    have e : 2 ^ N = 2 ^ (N - 7) * 2 ^ 7 := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    omega
