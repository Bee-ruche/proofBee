import Statements

theorem aux_length_pos (f n : Nat) : 0 < (Statements.encodeUAux f n).length := by
  cases f with
  | zero => simp [Statements.encodeUAux]
  | succ f =>
    unfold Statements.encodeUAux
    split <;> simp

/-- A number is below the power of two that its bytes can hold. -/
theorem aux_lt (f : Nat) : ∀ n, n ≤ f → n < 2 ^ (7 * (Statements.encodeUAux f n).length) := by
  induction f with
  | zero =>
    intro n h
    have h0 : n = 0 := by omega
    subst h0
    exact Nat.two_pow_pos _
  | succ f ih =>
    intro n h
    unfold Statements.encodeUAux
    split
    · rename_i hlt
      simpa using hlt
    · have h1 := ih (n / 2 ^ 7) (by omega)
      rw [List.length_cons, Nat.mul_add, Nat.pow_add]
      exact (Nat.div_lt_iff_lt_mul (by decide)).1 h1

/-- A number below `2 ^ (7 * k)` takes at most `k` bytes. -/
theorem aux_length_le (f : Nat) : ∀ n k, 0 < k → n < 2 ^ (7 * k) → (Statements.encodeUAux f n).length ≤ k := by
  induction f with
  | zero =>
    intro n k hk _
    simp only [Statements.encodeUAux, List.length_singleton]
    exact hk
  | succ f ih =>
    intro n k hk hn
    unfold Statements.encodeUAux
    split
    · exact hk
    · rename_i hge
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hj : 0 < j := by
        apply Nat.pos_of_ne_zero
        intro h0
        subst h0
        exact hge hn
      rw [Nat.mul_add, Nat.pow_add] at hn
      have h1 := ih (n / 2 ^ 7) j hj ((Nat.div_lt_iff_lt_mul (by decide)).2 hn)
      rw [List.length_cons]
      omega

theorem _root_.Statements.encode_u_length_pow.solution : type_of% @Statements.encode_u_length_pow := by
  intro a k hk
  have hpos : 0 < (Statements.encodeU a).length := aux_length_pos a a
  have hlt : a < 2 ^ (7 * (Statements.encodeU a).length) := aux_lt a a (Nat.le_refl a)
  apply aux_length_le _ _ _ (Nat.mul_pos hk hpos)
  have h := Nat.pow_lt_pow_left hlt (Nat.pos_iff_ne_zero.1 hk)
  rw [← Nat.pow_mul] at h
  have e : 7 * (k * (Statements.encodeU a).length) = 7 * (Statements.encodeU a).length * k := by
    rw [Nat.mul_comm k, Nat.mul_assoc]
  rw [e]
  exact h
