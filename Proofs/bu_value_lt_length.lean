import Statements

theorem _root_.Statements.bu_value_lt_length.solution : type_of% @Statements.bu_value_lt_length := by
  intro N bs n h
  induction h with
  | last h7 _ => simpa using h7
  | @more N n m bs h8 h7 _ _ ih =>
    have e : 2 ^ (7 * (n :: bs).length) = 2 ^ 7 * 2 ^ (7 * bs.length) := by
      rw [List.length_cons, Nat.mul_add, Nat.pow_add, Nat.mul_one]
      exact Nat.mul_comm _ _
    rw [e]
    omega
