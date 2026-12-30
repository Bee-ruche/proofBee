import Statements
open Statements

theorem _root_.Statements.bu_widen.solution : type_of% @Statements.bu_widen := by
  intro N M bs n h hNM
  induction h generalizing M with
  | last a b => exact Bu.last a (Nat.lt_of_lt_of_le b (Nat.pow_le_pow_right (by decide) hNM))
  | more a b c _ ih => exact Bu.more a b (by omega) (ih (M - 7) (by omega))
