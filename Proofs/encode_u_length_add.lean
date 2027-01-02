import Statements

/-- With enough fuel, a value is below `2 ^ (7 * length)`. -/
theorem lengthAdd_lt (f : Nat) : ∀ n : Nat, n ≤ f →
    n < 2 ^ (7 * (Statements.encodeUAux f n).length) := by
  induction f with
  | zero =>
    intro n hn
    have h0 : n = 0 := by omega
    subst h0
    exact Nat.pow_pos (by decide)
  | succ f ih =>
    intro n hn
    unfold Statements.encodeUAux
    rcases Nat.lt_or_ge n (2 ^ 7) with h | h
    focus
      rw [if_pos h]
      exact h
    rw [if_neg (Nat.not_lt.mpr h), List.length_cons, Nat.mul_succ, Nat.pow_add]
    have h1 := ih (n / 2 ^ 7) (by omega)
    omega

/-- A value below `2 ^ (7 * (k + 1))` takes at most `k + 1` bytes, whatever the fuel. -/
theorem lengthAdd_le (f : Nat) : ∀ n k : Nat, n < 2 ^ (7 * (k + 1)) →
    (Statements.encodeUAux f n).length ≤ k + 1 := by
  induction f with
  | zero =>
    intro n k _
    exact Nat.succ_le_succ (Nat.zero_le k)
  | succ f ih =>
    intro n k hn
    unfold Statements.encodeUAux
    rcases Nat.lt_or_ge n (2 ^ 7) with h | h
    focus
      rw [if_pos h]
      exact Nat.succ_le_succ (Nat.zero_le k)
    rw [if_neg (Nat.not_lt.mpr h), List.length_cons]
    cases k with
    | zero => omega
    | succ j =>
      rw [Nat.mul_succ, Nat.pow_add] at hn
      exact Nat.succ_le_succ (ih (n / 2 ^ 7) j (by omega))

/-- Two values below `2 ^ (7 * p)` and `2 ^ (7 * q)` have a sum of one more byte than the longer, at most. -/
theorem lengthAdd_sum (a b p q : Nat) (ha : a < 2 ^ (7 * p)) (hb : b < 2 ^ (7 * q)) :
    a + b < 2 ^ (7 * (max p q + 1)) := by
  have hp : 2 ^ (7 * p) ≤ 2 ^ (7 * max p q) := Nat.pow_le_pow_right (by decide) (by omega)
  have hq : 2 ^ (7 * q) ≤ 2 ^ (7 * max p q) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.mul_succ, Nat.pow_add]
  omega

theorem _root_.Statements.encode_u_length_add.solution : type_of% @Statements.encode_u_length_add := by
  intro a b
  unfold Statements.encodeU
  exact lengthAdd_le (a + b) (a + b) _
    (lengthAdd_sum a b _ _ (lengthAdd_lt a a (Nat.le_refl a)) (lengthAdd_lt b b (Nat.le_refl b)))
