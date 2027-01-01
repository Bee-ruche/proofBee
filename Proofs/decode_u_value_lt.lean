import Statements

/-- The bound, by induction on the bytes, for every width `N`, value `n` and rest. -/
theorem decode_u_value_lt_aux (bs : List Nat) : ∀ (N n : Nat) (rest : List Nat),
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

theorem _root_.Statements.decode_u_value_lt.solution : type_of% @Statements.decode_u_value_lt := by
  intro N bs rest n h
  exact decode_u_value_lt_aux bs N n rest h
