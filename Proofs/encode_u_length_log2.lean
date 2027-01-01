import Statements

/-- Seven bits dropped take seven from the binary logarithm. -/
theorem log2_div_seven_bits (n : Nat) (h : 128 ≤ n) : Nat.log2 n = Nat.log2 (n / 128) + 7 := by
  have hm : n / 128 ≠ 0 := by omega
  have hn : n ≠ 0 := by omega
  have hb := (Nat.log2_eq_iff hm).1 rfl
  generalize Nat.log2 (n / 128) = k at hb
  apply (Nat.log2_eq_iff hn).2
  have h1 : 2 ^ (k + 7) = 2 ^ k * 128 := Nat.pow_add 2 k 7
  have h2 : 2 ^ (k + 7 + 1) = 2 ^ k * 2 * 128 := by
    rw [Nat.pow_succ, h1]
    omega
  have h3 : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
  rw [h3] at hb
  rw [h1, h2]
  omega

/-- Below seven bits the binary logarithm is under seven. -/
theorem log2_lt_seven (n : Nat) (h : n < 128) : Nat.log2 n < 7 := by
  by_cases h0 : n = 0
  · subst h0
    decide
  · exact (Nat.log2_lt h0).2 h

/-- The encoder's loop, for any fuel that is enough. -/
theorem encodeUAux_length_log2 (fuel : Nat) :
    ∀ n, n ≤ fuel → (Statements.encodeUAux fuel n).length = Nat.log2 n / 7 + 1 := by
  induction fuel with
  | zero =>
    intro n hn
    have h0 : n = 0 := by omega
    subst h0
    decide
  | succ fuel ih =>
    intro n hn
    rw [Statements.encodeUAux]
    by_cases h : n < 2 ^ 7
    · rw [if_pos h]
      have hl := log2_lt_seven n h
      rw [List.length_singleton]
      omega
    · rw [if_neg h, List.length_cons, ih (n / 2 ^ 7) (by omega)]
      have hl := log2_div_seven_bits n (by omega)
      have he : n / 2 ^ 7 = n / 128 := rfl
      rw [he]
      omega

theorem _root_.Statements.encode_u_length_log2.solution : type_of% @Statements.encode_u_length_log2 := by
  intro n
  exact encodeUAux_length_log2 n n (Nat.le_refl n)
