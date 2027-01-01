import Statements

-- Any fuel that is at least `n` gives the same encoding.
theorem encodeUAux_fuel : ∀ (f g n : Nat), n ≤ f → n ≤ g →
    Statements.encodeUAux f n = Statements.encodeUAux g n
  | 0, 0, _, _, _ => rfl
  | 0, g + 1, n, hf, _ => by
    have h : n < 2 ^ 7 := by omega
    rw [Statements.encodeUAux, Statements.encodeUAux, if_pos h]
  | f + 1, 0, n, _, hg => by
    have h : n < 2 ^ 7 := by omega
    rw [Statements.encodeUAux, Statements.encodeUAux, if_pos h]
  | f + 1, g + 1, n, hf, hg => by
    rcases Nat.lt_or_ge n (2 ^ 7) with h | h
    rw [Statements.encodeUAux, Statements.encodeUAux, if_pos h, if_pos h]
    have h' : ¬ n < 2 ^ 7 := by omega
    have hf' : n / 2 ^ 7 ≤ f := by omega
    have hg' : n / 2 ^ 7 ≤ g := by omega
    rw [Statements.encodeUAux, Statements.encodeUAux, if_neg h', if_neg h',
      encodeUAux_fuel f g (n / 2 ^ 7) hf' hg']

theorem _root_.Statements.encode_u_cons.solution : type_of% @Statements.encode_u_cons := by
  intro n h
  cases n with
  | zero => omega
  | succ k =>
    have h' : ¬ k + 1 < 2 ^ 7 := by omega
    have hk : (k + 1) / 2 ^ 7 ≤ k := by omega
    unfold Statements.encodeU
    rw [Statements.encodeUAux, if_neg h',
      encodeUAux_fuel k ((k + 1) / 2 ^ 7) ((k + 1) / 2 ^ 7) hk (Nat.le_refl _)]
