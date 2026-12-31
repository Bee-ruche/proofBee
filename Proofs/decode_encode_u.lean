import Statements

/-- The decoder reads back the encoder's loop, for any fuel of at least `n`. -/
theorem decode_encodeUAux (fuel : Nat) : ∀ (N n : Nat) (rest : List Nat), n ≤ fuel → n < 2 ^ N →
    Statements.decodeU N (Statements.encodeUAux fuel n ++ rest) = some (n, rest) := by
  induction fuel with
  | zero =>
    intro N n rest hf hn
    have h7 : n < 2 ^ 7 := by omega
    simp only [Statements.encodeUAux, List.cons_append, List.nil_append, Statements.decodeU]
    rw [if_pos h7, if_pos hn]
  | succ fuel ih =>
    intro N n rest hf hn
    by_cases h7 : n < 2 ^ 7
    · simp only [Statements.encodeUAux]
      rw [if_pos h7]
      simp only [List.cons_append, List.nil_append, Statements.decodeU]
      rw [if_pos h7, if_pos hn]
    · have hN : N > 7 := by
        by_cases h : N > 7
        · exact h
        · have hp : 2 ^ N ≤ 2 ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
          omega
      have hpow : 2 ^ N = 2 ^ (N - 7) * 2 ^ 7 := by
        rw [← Nat.pow_add]
        congr 1
        omega
      have hq : n / 2 ^ 7 < 2 ^ (N - 7) := by omega
      have hd := ih (N - 7) (n / 2 ^ 7) rest (by omega) hq
      have h1 : ¬ n % 2 ^ 7 + 2 ^ 7 < 2 ^ 7 := by omega
      have h2 : n % 2 ^ 7 + 2 ^ 7 < 2 ^ 8 ∧ N > 7 := ⟨by omega, hN⟩
      have h3 : 2 ^ 7 * (n / 2 ^ 7) + (n % 2 ^ 7 + 2 ^ 7 - 2 ^ 7) = n := by omega
      simp only [Statements.encodeUAux]
      rw [if_neg h7]
      simp only [List.cons_append, Statements.decodeU]
      rw [if_neg h1, if_pos h2, hd]
      simp only [h3]

theorem _root_.Statements.decode_encode_u.solution : type_of% @Statements.decode_encode_u := by
  intro N n rest hn
  exact decode_encodeUAux n N n rest (Nat.le_refl n) hn
