import Statements

/-- With enough fuel, a value is below `2 ^ (7 * length)`. -/
theorem lengthMul_lt (f : Nat) : ∀ n : Nat, n ≤ f →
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
    by_cases h : n < 2 ^ 7
    · rw [if_pos h]
      exact h
    · rw [if_neg h, List.length_cons, Nat.mul_succ, Nat.pow_add]
      have h1 := ih (n / 2 ^ 7) (by omega)
      omega

/-- A value below `2 ^ (7 * k)`, with `k ≥ 1`, takes at most `k` bytes. -/
theorem lengthMul_le (f : Nat) : ∀ n k : Nat, 1 ≤ k → n < 2 ^ (7 * k) →
    (Statements.encodeUAux f n).length ≤ k := by
  induction f with
  | zero =>
    intro n k hk _
    exact hk
  | succ f ih =>
    intro n k hk hn
    unfold Statements.encodeUAux
    by_cases h : n < 2 ^ 7
    · rw [if_pos h]
      exact hk
    · rw [if_neg h, List.length_cons]
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [Nat.mul_succ, Nat.pow_add] at hn
      have hj : 1 ≤ j := by
        rcases Nat.eq_zero_or_pos j with h0 | h0
        · subst h0
          simp at hn
          omega
        · exact h0
      have h1 := ih (n / 2 ^ 7) j hj (by omega)
      omega

/-- Every encoding holds at least one byte. -/
theorem lengthMul_pos (f n : Nat) : 1 ≤ (Statements.encodeUAux f n).length := by
  cases f with
  | zero => exact Nat.le_refl 1
  | succ f =>
    unfold Statements.encodeUAux
    by_cases h : n < 2 ^ 7
    · rw [if_pos h]
      exact Nat.le_refl 1
    · rw [if_neg h, List.length_cons]
      omega

theorem _root_.Statements.encode_u_length_mul.solution : type_of% @Statements.encode_u_length_mul := by
  intro a b
  unfold Statements.encodeU
  have ha := lengthMul_lt a a (Nat.le_refl a)
  have hb := lengthMul_lt b b (Nat.le_refl b)
  have hp := lengthMul_pos a a
  apply lengthMul_le
  · omega
  · rw [Nat.mul_add, Nat.pow_add]
    exact Nat.mul_lt_mul'' ha hb
