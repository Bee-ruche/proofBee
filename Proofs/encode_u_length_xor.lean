import Statements

theorem encodeUAux_length_pos (f n : Nat) : 0 < (Statements.encodeUAux f n).length := by
  cases f with
  | zero => simp [Statements.encodeUAux]
  | succ f =>
    unfold Statements.encodeUAux
    split <;> simp

/-- With enough fuel, `k` bytes are enough for `n` if and only if `n` has at most `7 * k` bits. -/
theorem encodeUAux_length_le_iff (f : Nat) : ∀ n k : Nat, n ≤ f → 0 < k →
    ((Statements.encodeUAux f n).length ≤ k ↔ n < 2 ^ (7 * k)) := by
  induction f with
  | zero =>
    intro n k hn hk
    have h0 : n = 0 := by omega
    subst h0
    have hp : 0 < 2 ^ (7 * k) := Nat.pow_pos (by decide)
    simp only [Statements.encodeUAux, List.length_singleton]
    omega
  | succ f ih =>
    intro n k hn hk
    unfold Statements.encodeUAux
    split
    · rename_i h
      have hp : 2 ^ 7 ≤ 2 ^ (7 * k) := Nat.pow_le_pow_right (by decide) (by omega)
      simp only [List.length_singleton]
      omega
    · rename_i h
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hpos := encodeUAux_length_pos f (n / 2 ^ 7)
      simp only [List.length_cons]
      by_cases hj : j = 0
      · subst hj
        omega
      · have hi := ih (n / 2 ^ 7) j (by omega) (by omega)
        have hs : 2 ^ (7 * (j + 1)) = 2 ^ (7 * j) * 2 ^ 7 := by
          rw [← Nat.pow_add, Nat.mul_succ]
        have hd : n / 2 ^ 7 < 2 ^ (7 * j) ↔ n < 2 ^ (7 * j) * 2 ^ 7 :=
          Nat.div_lt_iff_lt_mul (by decide)
        rw [hs, ← hd, ← hi]
        omega

theorem encodeU_length_le_iff (n k : Nat) (hk : 0 < k) :
    (Statements.encodeU n).length ≤ k ↔ n < 2 ^ (7 * k) :=
  encodeUAux_length_le_iff n n k (Nat.le_refl n) hk

/-- The bound alone: an « exclusive or » takes no more bytes than the longer of its two terms. -/
theorem encodeU_length_xor_le (a b : Nat) : (Statements.encodeU (a ^^^ b)).length ≤
    max (Statements.encodeU a).length (Statements.encodeU b).length := by
  have pa : 0 < (Statements.encodeU a).length := encodeUAux_length_pos a a
  have pm := Nat.lt_of_lt_of_le pa (Nat.le_max_left _ (Statements.encodeU b).length)
  exact (encodeU_length_le_iff _ _ pm).2 (Nat.xor_lt_two_pow
    ((encodeU_length_le_iff a _ pm).1 (Nat.le_max_left _ _))
    ((encodeU_length_le_iff b _ pm).1 (Nat.le_max_right _ _)))

theorem _root_.Statements.encode_u_length_xor.solution : type_of% @Statements.encode_u_length_xor := by
  intro a b
  have h := encodeU_length_xor_le a b
  refine ⟨h, fun hne => ?_⟩
  -- Each term is the « exclusive or » of the other one and of `a ^^^ b`, so the bound holds of it too.
  have ha := encodeU_length_xor_le (a ^^^ b) b
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at ha
  have hb := encodeU_length_xor_le a (a ^^^ b)
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at hb
  omega
