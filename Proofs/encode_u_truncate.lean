import Statements

/-- When the encoder's loop writes more than one byte, it writes the low seven bits with the high bit set, then goes on
with the other bits. -/
theorem encodeUAux_step_truncate (k fuel n : Nat) (h : k + 1 < (Statements.encodeUAux fuel n).length) :
    ∃ fuel', Statements.encodeUAux fuel n = (n % 2 ^ 7 + 2 ^ 7) :: Statements.encodeUAux fuel' (n / 2 ^ 7) := by
  cases fuel with
  | zero =>
    simp only [Statements.encodeUAux, List.length_cons, List.length_nil] at h
    omega
  | succ fuel =>
    by_cases hs : n < 2 ^ 7
    · simp only [Statements.encodeUAux, if_pos hs, List.length_cons, List.length_nil] at h
      omega
    · exact ⟨fuel, by simp only [Statements.encodeUAux, if_neg hs]⟩

/-- The statement for the encoder's loop, whatever its fuel. -/
theorem encodeUAux_truncate (k : Nat) : ∀ fuel n : Nat, k < (Statements.encodeUAux fuel n).length →
    Statements.Bu (7 * (k + 1)) ((Statements.encodeUAux fuel n).take k ++ [n / 2 ^ (7 * k) % 2 ^ 7])
      (n % 2 ^ (7 * (k + 1))) := by
  induction k with
  | zero =>
    intro fuel n _
    have hlt : n % 2 ^ 7 < 2 ^ 7 := Nat.mod_lt _ (by decide)
    rw [List.take_zero, List.nil_append, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
    exact Statements.Bu.last hlt hlt
  | succ k ih =>
    intro fuel n h
    obtain ⟨fuel', e⟩ := encodeUAux_step_truncate k fuel n h
    rw [e, List.length_cons] at h
    have hb := ih fuel' (n / 2 ^ 7) (Nat.lt_of_succ_lt_succ h)
    have hlt : n % 2 ^ 7 < 2 ^ 7 := Nat.mod_lt _ (by decide)
    have hd : n / 2 ^ 7 / 2 ^ (7 * k) = n / 2 ^ (7 * (k + 1)) := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, show 7 + 7 * k = 7 * (k + 1) by omega]
    have hv : n % 2 ^ (7 * (k + 1 + 1)) =
        2 ^ 7 * (n / 2 ^ 7 % 2 ^ (7 * (k + 1))) + (n % 2 ^ 7 + 2 ^ 7 - 2 ^ 7) := by
      rw [show 7 * (k + 1 + 1) = 7 + 7 * (k + 1) by omega, Nat.pow_add, Nat.mod_mul, Nat.add_sub_cancel,
        Nat.add_comm]
    rw [hd] at hb
    rw [e, List.take_succ_cons, List.cons_append, hv]
    refine Statements.Bu.more (by omega) (by omega) (by omega) ?_
    rw [show 7 * (k + 1 + 1) - 7 = 7 * (k + 1) by omega]
    exact hb

theorem _root_.Statements.encode_u_truncate.solution : type_of% @Statements.encode_u_truncate := by
  intro n k h
  exact encodeUAux_truncate k n n h
