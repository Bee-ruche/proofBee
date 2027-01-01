import Statements

/-- Seven bits dropped take seven from the binary logarithm. -/
theorem log2_drop_seven (n : Nat) (h : 128 ≤ n) : Nat.log2 n = Nat.log2 (n / 128) + 7 := by
  have hm : n / 128 ≠ 0 := by omega
  have hn : n ≠ 0 := by omega
  have hb := (Nat.log2_eq_iff hm).mp rfl
  generalize Nat.log2 (n / 128) = k at hb
  apply (Nat.log2_eq_iff hn).mpr
  have h1 : 2 ^ (k + 7) = 2 ^ k * 128 := Nat.pow_add 2 k 7
  have h2 : 2 ^ (k + 7 + 1) = 2 ^ k * 2 * 128 := by
    rw [Nat.pow_succ, h1]
    omega
  have h3 : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
  rw [h3] at hb
  rw [h1, h2]
  omega

/-- The lowest bit does not change the binary logarithm (`Nat.log2 0 = Nat.log2 1 = 0`). -/
theorem log2_low_bit (b : Nat) : Nat.log2 (2 * b + 1) = Nat.log2 (2 * b) := by
  rcases Nat.eq_zero_or_pos b with h | h
  subst h
  decide
  have hm : 2 * b ≠ 0 := by omega
  have hn : 2 * b + 1 ≠ 0 := by omega
  have hb := (Nat.log2_eq_iff hm).mp rfl
  generalize Nat.log2 (2 * b) = k at hb
  apply (Nat.log2_eq_iff hn).mpr
  have h3 : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
  rw [h3] at hb
  rw [h3]
  omega

/-- One more byte of the signed encoder is seven more bits of `2 * a`. -/
theorem log2_double_step (a : Nat) (h : 64 ≤ a) : Nat.log2 (2 * a) = Nat.log2 (2 * (a / 128)) + 7 := by
  rw [log2_drop_seven (2 * a) (by omega)]
  have hc : 2 * a / 128 = 2 * (a / 128) ∨ 2 * a / 128 = 2 * (a / 128) + 1 := by omega
  rcases hc with hc | hc
  rw [hc]
  rw [hc, log2_low_bit]

/-- Below seven bits the binary logarithm is under seven. -/
theorem log2_under_seven (n : Nat) (h : n < 128) : Nat.log2 n < 7 := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  subst h0
  decide
  exact (Nat.log2_lt (by omega)).mpr h

/-- The encoder's loop, for any fuel that is enough; `a` is `i`, or its complement when `i` is negative. -/
theorem encodeSAux_length_log2 (fuel : Nat) : ∀ (i : Int) (a : Nat), i.natAbs ≤ fuel →
    (i = (a : Int) ∨ i = -(a : Int) - 1) →
      (Statements.encodeSAux fuel i).length = Nat.log2 (2 * a) / 7 + 1 := by
  induction fuel with
  | zero =>
    intro i a hf ha
    have h0 : a = 0 := by omega
    subst h0
    rw [Statements.encodeSAux, List.length_singleton]
    decide
  | succ fuel ih =>
    intro i a hf ha
    rw [Statements.encodeSAux]
    rcases Nat.lt_or_ge a 64 with h | h
    have hin : -2 ^ 6 ≤ i ∧ i < 2 ^ 6 := by omega
    have hl := log2_under_seven (2 * a) (by omega)
    rw [if_pos hin, List.length_singleton]
    omega
    have hout : ¬(-2 ^ 6 ≤ i ∧ i < 2 ^ 6) := by omega
    rw [if_neg hout, List.length_cons, ih (i / 2 ^ 7) (a / 128) (by omega) (by omega), log2_double_step a h]
    omega

theorem _root_.Statements.encode_s_length_log2.solution : type_of% @Statements.encode_s_length_log2 := by
  intro i
  apply encodeSAux_length_log2 i.natAbs i _ (Nat.le_refl _)
  split <;> omega
