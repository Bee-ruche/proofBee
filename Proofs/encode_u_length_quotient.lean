import Statements

/-- A value is below the power of two its encoding has room for. -/
theorem lenq_lt_pow (fuel : Nat) : ∀ n : Nat, n ≤ fuel →
    n < 2 ^ (7 * (Statements.encodeUAux fuel n).length) := by
  induction fuel with
  | zero =>
    intro n hn
    have h0 : n = 0 := by omega
    subst h0
    exact Nat.two_pow_pos _
  | succ fuel ih =>
    intro n hn
    unfold Statements.encodeUAux
    by_cases h : n < 2 ^ 7
    · rw [if_pos h]
      exact h
    · rw [if_neg h, List.length_cons, Nat.mul_add, Nat.pow_add]
      have h1 := ih (n / 2 ^ 7) (by omega)
      omega

/-- A value below `2 ^ (7 * (k + 1))` takes `k + 1` bytes at most. -/
theorem lenq_le (k : Nat) : ∀ fuel n : Nat, n < 2 ^ (7 * (k + 1)) →
    (Statements.encodeUAux fuel n).length ≤ k + 1 := by
  induction k with
  | zero =>
    intro fuel n hn
    have h : n < 2 ^ 7 := hn
    cases fuel with
    | zero => exact Nat.le_refl 1
    | succ fuel =>
      unfold Statements.encodeUAux
      rw [if_pos h]
      exact Nat.le_refl 1
  | succ k ih =>
    intro fuel n hn
    cases fuel with
    | zero => exact Nat.succ_le_succ (Nat.zero_le _)
    | succ fuel =>
      unfold Statements.encodeUAux
      by_cases h : n < 2 ^ 7
      · rw [if_pos h]
        exact Nat.succ_le_succ (Nat.zero_le _)
      · rw [if_neg h, List.length_cons]
        rw [Nat.mul_add 7 (k + 1) 1, Nat.pow_add] at hn
        exact Nat.succ_le_succ (ih fuel (n / 2 ^ 7) (by omega))

/-- An encoding holds one byte at least. -/
theorem lenq_pos (fuel n : Nat) : 0 < (Statements.encodeUAux fuel n).length := by
  cases fuel with
  | zero => exact Nat.zero_lt_one
  | succ fuel =>
    unfold Statements.encodeUAux
    by_cases h : n < 2 ^ 7
    · rw [if_pos h]
      exact Nat.zero_lt_one
    · rw [if_neg h, List.length_cons]
      exact Nat.succ_pos _

/-- The same bound, for a number of bytes written as a sum whose second term is not 0. -/
theorem lenq_bound (a x y : Nat) (hy : 0 < y) (h : a < 2 ^ (7 * (x + y))) :
    (Statements.encodeUAux a a).length ≤ x + y := by
  cases y with
  | zero => exact absurd hy (Nat.lt_irrefl 0)
  | succ z => exact lenq_le (x + z) a a h

theorem _root_.Statements.encode_u_length_quotient.solution : type_of% @Statements.encode_u_length_quotient := by
  intro a b hb
  unfold Statements.encodeU
  have hq := lenq_lt_pow (a / b) (a / b) (Nat.le_refl _)
  have hd := lenq_lt_pow b b (Nat.le_refl _)
  have hp := lenq_pos b b
  have ha : a < (a / b + 1) * b := by
    have h1 := Nat.div_add_mod a b
    have h2 := Nat.mod_lt a hb
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (a / b) b]
    omega
  have hm := Nat.mul_le_mul (Nat.succ_le_of_lt hq) (Nat.le_of_lt hd)
  rw [← Nat.pow_add, ← Nat.mul_add] at hm
  have hlt := Nat.lt_of_lt_of_le ha hm
  exact lenq_bound a _ _ hp hlt
