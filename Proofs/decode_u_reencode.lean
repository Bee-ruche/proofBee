import Statements

/-- The bound, by induction on the bytes, for every width `N`, value `n` and rest. -/
theorem reencode_value_lt (bs : List Nat) : ∀ (N n : Nat) (rest : List Nat),
    Statements.decodeU N bs = some (n, rest) → n < 2 ^ N := by
  induction bs with
  | nil =>
    intro N n rest h
    simp [Statements.decodeU] at h
  | cons b tl ih =>
    intro N n rest h
    rw [Statements.decodeU] at h
    rcases Nat.lt_or_ge b (2 ^ 7) with hb | hb
    -- the last byte: the decoder itself tests `b < 2 ^ N`
    rw [if_pos hb] at h
    rcases Nat.lt_or_ge b (2 ^ N) with hn | hn
    rw [if_pos hn] at h
    injection h with h
    injection h with h₁ h₂
    rw [← h₁]
    exact hn
    rw [if_neg (Nat.not_lt.mpr hn)] at h
    cases h
    -- a continuation byte: `2 ^ N = 2 ^ (N - 7) * 2 ^ 7`
    rw [if_neg (Nat.not_lt.mpr hb)] at h
    rcases Classical.em (b < 2 ^ 8 ∧ N > 7) with hc | hc
    rw [if_pos hc] at h
    generalize hr : Statements.decodeU (N - 7) tl = r at h
    cases r with
    | none => cases h
    | some p =>
      cases p with
      | mk m rest' =>
        have hm : m < 2 ^ (N - 7) := ih (N - 7) m rest' hr
        have hp : 2 ^ N = 2 ^ (N - 7) * 2 ^ 7 := by
          rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hc.right)]
        have hb8 : b < 2 ^ 8 := hc.left
        injection h with h
        injection h with h₁ h₂
        omega
    rw [if_neg hc] at h
    cases h

/-- The decoder reads back the encoder's loop, for any fuel of at least `n`. -/
theorem reencode_read_back (fuel : Nat) : ∀ (N n : Nat) (rest : List Nat), n ≤ fuel → n < 2 ^ N →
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

theorem _root_.Statements.decode_u_reencode.solution : type_of% @Statements.decode_u_reencode := by
  intro N bs rest n h
  exact reencode_read_back n N n rest (Nat.le_refl n) (reencode_value_lt bs N n rest h)
