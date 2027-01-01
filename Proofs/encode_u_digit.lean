import Statements

theorem encodeUAux_length_pos (f n : Nat) : 0 < (Statements.encodeUAux f n).length := by
  cases f with
  | zero => exact Nat.zero_lt_one
  | succ f =>
    unfold Statements.encodeUAux
    split <;> exact Nat.succ_pos _

/-- A one-byte encoding has the byte `n` alone. -/
theorem single_digit (n k : Nat) (hn : n < 2 ^ 7) (h : k < [n].length) :
    [n][k]? = some (n / 2 ^ (7 * k) % 2 ^ 7 + if k + 1 < [n].length then 2 ^ 7 else 0) := by
  have hk : k = 0 := Nat.lt_one_iff.mp h
  subst hk
  have hm : n / 2 ^ (7 * 0) % 2 ^ 7 = n := by
    rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hn]
  rw [hm, if_neg (show ¬ 0 + 1 < [n].length from Nat.lt_irrefl 1)]
  rfl

/-- The statement for the loop, with any fuel that is enough. -/
theorem encodeUAux_digit (f : Nat) : ∀ n k : Nat, n ≤ f → k < (Statements.encodeUAux f n).length →
    (Statements.encodeUAux f n)[k]? =
      some (n / 2 ^ (7 * k) % 2 ^ 7 + if k + 1 < (Statements.encodeUAux f n).length then 2 ^ 7 else 0) := by
  induction f with
  | zero =>
    intro n k hn h
    exact single_digit n k (by omega) h
  | succ f ih =>
    intro n k hn
    rcases Nat.lt_or_ge n (2 ^ 7) with hlt | hge
    rw [Statements.encodeUAux, if_pos hlt]
    exact single_digit n k hlt
    rw [Statements.encodeUAux, if_neg (Nat.not_lt.mpr hge)]
    intro h
    cases k with
    | zero =>
      have hp := encodeUAux_length_pos f (n / 2 ^ 7)
      rw [if_pos (by rw [List.length_cons]; omega), Nat.mul_zero, Nat.pow_zero, Nat.div_one]
      rfl
    | succ k =>
      have hk : k < (Statements.encodeUAux f (n / 2 ^ 7)).length := Nat.lt_of_succ_lt_succ h
      have hd : n / 2 ^ (7 * (k + 1)) = n / 2 ^ 7 / 2 ^ (7 * k) := by
        rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.mul_add, Nat.mul_one, Nat.add_comm 7]
      rw [List.getElem?_cons_succ, ih (n / 2 ^ 7) k (by omega) hk, hd, List.length_cons]
      simp only [Nat.add_lt_add_iff_right]

theorem _root_.Statements.encode_u_digit.solution : type_of% @Statements.encode_u_digit := by
  intro n k h
  exact encodeUAux_digit n n k (Nat.le_refl n) h
