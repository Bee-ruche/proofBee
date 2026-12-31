import Statements

/-- The bound holds at any fuel: with none left, the encoder writes one byte. -/
theorem encodeUAux_length_le_of_lt (fuel : Nat) :
    ∀ n k : Nat, 0 < k → n < 2 ^ (7 * k) → (Statements.encodeUAux fuel n).length ≤ k := by
  induction fuel with
  | zero =>
    intro n k hk _
    exact hk
  | succ fuel ih =>
    intro n k hk hn
    unfold Statements.encodeUAux
    split
    exact hk
    rename_i hge
    cases k with
    | zero => exact absurd hk (Nat.lt_irrefl 0)
    | succ j =>
      have hpow : 2 ^ (7 * (j + 1)) = 2 ^ 7 * 2 ^ (7 * j) := by
        rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm]
      rw [hpow] at hn
      have hj : 0 < j := by
        cases j with
        | zero => exact absurd hn hge
        | succ i => exact Nat.succ_pos i
      exact Nat.succ_le_succ (ih (n / 2 ^ 7) j hj (Nat.div_lt_of_lt_mul hn))

theorem _root_.Statements.encode_u_length_le.solution : type_of% @Statements.encode_u_length_le := by
  intro n k hk hn
  exact encodeUAux_length_le_of_lt n n k hk hn
