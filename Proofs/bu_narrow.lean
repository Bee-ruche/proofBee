import Statements

theorem bu_narrow_length_pos {N n : Nat} {bs : List Nat} (h : Statements.Bu N bs n) : 0 < bs.length := by
  cases h with
  | last _ _ => exact Nat.succ_pos _
  | more _ _ _ _ => exact Nat.succ_pos _

theorem _root_.Statements.bu_narrow.solution : type_of% @Statements.bu_narrow := by
  intro N M bs n h
  induction h generalizing N with
  | last h7 _ =>
    intro hn _
    exact Statements.Bu.last h7 hn
  | more h8 h7 _ hb ih =>
    intro hn hl
    have hpos := bu_narrow_length_pos hb
    rw [List.length_cons] at hl
    have hN : N > 7 := by omega
    have hpow : 2 ^ N = 2 ^ 7 * 2 ^ (N - 7) := by
      rw [← Nat.pow_add]
      exact congrArg (fun k => 2 ^ k) (by omega)
    refine Statements.Bu.more h8 h7 hN (ih (N - 7) ?_ ?_)
    rw [hpow] at hn
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hn)
    omega
