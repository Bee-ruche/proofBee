import Statements

theorem range_pow_pos (k : Nat) : (0 : Int) < 2 ^ k :=
  Int.pow_pos (by decide)

theorem range_pow_cast (k : Nat) : ((2 ^ k : Nat) : Int) = 2 ^ k := by
  rw [Int.natCast_pow]
  rfl

/-- Seven bits more at the bottom: also when `N - 7` is 1, where both sides are `2 ^ 7`. -/
theorem range_pow_step (N : Nat) (h : N > 7) : (2 : Int) ^ (N - 1) = 2 ^ (N - 7 - 1) * 128 := by
  have e : N - 1 = (N - 7 - 1) + 7 := by omega
  rw [e, Int.pow_add]
  rfl

theorem decode_range (bs : List Nat) : ∀ (N : Nat) (rest : List Nat) (i : Int),
    Statements.decodeS N bs = some (i, rest) → -2 ^ (N - 1) ≤ i ∧ i < 2 ^ (N - 1) := by
  induction bs with
  | nil =>
    intro N rest i h
    simp [Statements.decodeS] at h
  | cons n tl ih =>
    intro N rest i h
    have hp := range_pow_pos (N - 1)
    have hc := range_pow_cast (N - 1)
    unfold Statements.decodeS at h
    rcases Nat.lt_or_ge n (2 ^ 6) with h6 | h6
    rw [if_pos h6] at h
    rcases Nat.lt_or_ge n (2 ^ (N - 1)) with hn | hn
    rw [if_pos hn] at h
    injection h with h
    injection h with h _
    generalize (2 : Int) ^ (N - 1) = p at *
    generalize (2 : Nat) ^ (N - 1) = q at *
    omega
    rw [if_neg (Nat.not_lt.mpr hn)] at h
    cases h
    rw [if_neg (Nat.not_lt.mpr h6)] at h
    rcases Nat.lt_or_ge n (2 ^ 7) with h7 | h7
    rw [if_pos h7] at h
    rcases Classical.em ((n : Int) ≥ 2 ^ 7 - 2 ^ (N - 1)) with hn | hn
    rw [if_pos hn] at h
    injection h with h
    injection h with h _
    generalize (2 : Int) ^ (N - 1) = p at *
    omega
    rw [if_neg hn] at h
    cases h
    rw [if_neg (Nat.not_lt.mpr h7)] at h
    rcases Classical.em (n < 2 ^ 8 ∧ N > 7) with hn | hn
    rw [if_pos hn] at h
    generalize hr : Statements.decodeS (N - 7) tl = r at h
    cases r with
    | none => cases h
    | some v =>
      have hv := ih (N - 7) v.snd v.fst hr
      injection h with h
      injection h with h _
      have h8 := hn.left
      rw [range_pow_step N hn.right]
      generalize (2 : Int) ^ (N - 7 - 1) = p at *
      omega
    rw [if_neg hn] at h
    cases h

theorem _root_.Statements.decode_s_value_range.solution : type_of% @Statements.decode_s_value_range := by
  intro N bs rest i h
  exact decode_range bs N rest i h
