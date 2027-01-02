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

theorem _root_.Statements.encode_u_length_or.solution : type_of% @Statements.encode_u_length_or := by
  intro a b
  have pa : 0 < (Statements.encodeU a).length := encodeUAux_length_pos a a
  have po : 0 < (Statements.encodeU (a ||| b)).length := encodeUAux_length_pos _ _
  have pb : 0 < (Statements.encodeU b).length := encodeUAux_length_pos b b
  apply Nat.le_antisymm
  · have pm := Nat.lt_of_lt_of_le pa (Nat.le_max_left _ (Statements.encodeU b).length)
    exact (encodeU_length_le_iff _ _ pm).2 (Nat.or_lt_two_pow
      ((encodeU_length_le_iff a _ pm).1 (Nat.le_max_left _ _))
      ((encodeU_length_le_iff b _ pm).1 (Nat.le_max_right _ _)))
  · have ho := (encodeU_length_le_iff _ _ po).1 (Nat.le_refl _)
    exact Nat.max_le.2
      ⟨(encodeU_length_le_iff a _ po).2 (Nat.lt_of_le_of_lt Nat.left_le_or ho),
       (encodeU_length_le_iff b _ po).2 (Nat.lt_of_le_of_lt Nat.right_le_or ho)⟩
