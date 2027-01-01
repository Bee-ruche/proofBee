import Statements

/-- The fuel does not matter once it is at least the value. -/
theorem shift_fuel (f : Nat) : ∀ g n : Nat, n ≤ f → n ≤ g →
    Statements.encodeUAux f n = Statements.encodeUAux g n := by
  induction f with
  | zero =>
    intro g n hf hg
    have h0 : n = 0 := by omega
    subst h0
    cases g with
    | zero => rfl
    | succ g => simp [Statements.encodeUAux]
  | succ f ih =>
    intro g n hf hg
    cases g with
    | zero =>
      have h0 : n = 0 := by omega
      subst h0
      simp [Statements.encodeUAux]
    | succ g =>
      rcases Nat.lt_or_ge n (2 ^ 7) with h | h
      rw [Statements.encodeUAux, Statements.encodeUAux, if_pos h, if_pos h]
      have h' : ¬ n < 2 ^ 7 := Nat.not_lt.mpr h
      rw [Statements.encodeUAux, Statements.encodeUAux, if_neg h', if_neg h',
        ih g (n / 2 ^ 7) (by omega) (by omega)]

/-- One more factor `2 ^ 7` is one more byte `0x80` in front. -/
theorem shift_one (m : Nat) (h : 0 < m) :
    Statements.encodeU (2 ^ 7 * m) = 0x80 :: Statements.encodeU m := by
  have h1 : 2 ^ 7 * m = (2 ^ 7 * m - 1) + 1 := by omega
  have h2 : ¬ 2 ^ 7 * m < 2 ^ 7 := by omega
  have h3 : 2 ^ 7 * m % 2 ^ 7 = 0 := Nat.mul_mod_right _ _
  have h4 : 2 ^ 7 * m / 2 ^ 7 = m := by omega
  have h5 : Statements.encodeUAux (2 ^ 7 * m) (2 ^ 7 * m)
      = Statements.encodeUAux ((2 ^ 7 * m - 1) + 1) (2 ^ 7 * m) :=
    shift_fuel _ _ _ (Nat.le_refl _) (by omega)
  rw [Statements.encodeU, h5, Statements.encodeUAux, if_neg h2, h3, h4, Statements.encodeU,
    shift_fuel (2 ^ 7 * m - 1) m m (by omega) (Nat.le_refl _)]

theorem _root_.Statements.encode_u_shift.solution : type_of% @Statements.encode_u_shift := by
  intro n k h
  induction k with
  | zero => simp
  | succ k ih =>
    have e : 2 ^ (7 * (k + 1)) * n = 2 ^ 7 * (2 ^ (7 * k) * n) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm, Nat.pow_add, Nat.mul_assoc]
    rw [e, shift_one _ (Nat.mul_pos (Nat.pow_pos (by decide)) h), ih, List.replicate_succ,
      List.cons_append]
