import Statements

theorem lenmax_lower (f : Nat) : ∀ n : Nat, n ≤ f →
    n < 2 ^ (7 * (Statements.encodeUAux f n).length) := by
  induction f with
  | zero =>
    intro n hn
    have h0 : n = 0 := by omega
    subst h0
    exact Nat.two_pow_pos _
  | succ f ih =>
    intro n hn
    rcases Nat.lt_or_ge n (2 ^ 7) with h | h
    rw [Statements.encodeUAux, if_pos h]
    exact h
    rw [Statements.encodeUAux, if_neg (Nat.not_lt.mpr h), List.length_cons, Nat.mul_succ, Nat.pow_add]
    have h1 := ih (n / 2 ^ 7) (by omega)
    omega

theorem lenmax_upper (f : Nat) : ∀ n k : Nat, n < 2 ^ (7 * (k + 1)) →
    (Statements.encodeUAux f n).length ≤ k + 1 := by
  induction f with
  | zero =>
    intro n k hn
    rw [Statements.encodeUAux, List.length_singleton]
    omega
  | succ f ih =>
    intro n k hn
    rcases Nat.lt_or_ge n (2 ^ 7) with h | h
    rw [Statements.encodeUAux, if_pos h, List.length_singleton]
    omega
    rw [Statements.encodeUAux, if_neg (Nat.not_lt.mpr h), List.length_cons]
    cases k with
    | zero => exact absurd hn (Nat.not_lt.mpr h)
    | succ k =>
      rw [Nat.mul_succ, Nat.pow_add] at hn
      have h1 := ih (n / 2 ^ 7) k (by omega)
      omega

theorem _root_.Statements.encode_u_length_max.solution : type_of% @Statements.encode_u_length_max := by
  intro N hN
  have hpos : 0 < 2 ^ N := Nat.two_pow_pos N
  have h1 := lenmax_lower (2 ^ N - 1) (2 ^ N - 1) (Nat.le_refl _)
  have h2 : N ≤ 7 * (Statements.encodeUAux (2 ^ N - 1) (2 ^ N - 1)).length :=
    (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp (by omega)
  have h3 : 2 ^ N ≤ 2 ^ (7 * ((N - 1) / 7 + 1)) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h4 := lenmax_upper (2 ^ N - 1) (2 ^ N - 1) ((N - 1) / 7) (by omega)
  show (Statements.encodeUAux (2 ^ N - 1) (2 ^ N - 1)).length = (N + 6) / 7
  omega
