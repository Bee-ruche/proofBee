import Statements

/-- The decoder's result is the same at any larger width, with both widths general for the induction. -/
theorem decodeS_widen_aux (bs : List Nat) : ∀ (N M : Nat) (rest : List Nat) (i : Int), N ≤ M →
    Statements.decodeS N bs = some (i, rest) → Statements.decodeS M bs = some (i, rest) := by
  induction bs with
  | nil =>
    intro N M rest i _ h
    simp [Statements.decodeS] at h
  | cons n tl ih =>
    intro N M rest i hNM h
    have hp : 2 ^ (N - 1) ≤ 2 ^ (M - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hpi : (2 : Int) ^ (N - 1) ≤ 2 ^ (M - 1) := by exact_mod_cast hp
    unfold Statements.decodeS at h
    unfold Statements.decodeS
    rcases Nat.lt_or_ge n (2 ^ 6) with h6 | h6
    focus
      rw [if_pos h6] at h
      rw [if_pos h6]
      rcases Nat.lt_or_ge n (2 ^ (N - 1)) with hn | hn
      focus
        rw [if_pos hn] at h
        rw [if_pos (Nat.lt_of_lt_of_le hn hp)]
        exact h
      rw [if_neg (Nat.not_lt.mpr hn)] at h
      exact nomatch h
    rw [if_neg (Nat.not_lt.mpr h6)] at h
    rw [if_neg (Nat.not_lt.mpr h6)]
    rcases Nat.lt_or_ge n (2 ^ 7) with h7 | h7
    focus
      rw [if_pos h7] at h
      rw [if_pos h7]
      rcases Classical.em ((n : Int) ≥ 2 ^ 7 - 2 ^ (N - 1)) with hn | hn
      focus
        rw [if_pos hn] at h
        rw [if_pos (Int.le_trans (Int.sub_le_sub_left hpi _) hn)]
        exact h
      rw [if_neg hn] at h
      exact nomatch h
    rw [if_neg (Nat.not_lt.mpr h7)] at h
    rw [if_neg (Nat.not_lt.mpr h7)]
    rcases Classical.em (n < 2 ^ 8 ∧ N > 7) with hc | hc
    focus
      rw [if_pos hc] at h
      rw [if_pos ⟨hc.left, Nat.lt_of_lt_of_le hc.right hNM⟩]
      generalize hd : Statements.decodeS (N - 7) tl = r at h
      cases r with
      | none => exact nomatch h
      | some p =>
        obtain ⟨j, tl'⟩ := p
        rw [ih (N - 7) (M - 7) tl' j (Nat.sub_le_sub_right hNM 7) hd]
        exact h
    rw [if_neg hc] at h
    exact nomatch h

theorem _root_.Statements.decode_s_widen.solution : type_of% @Statements.decode_s_widen := by
  intro N M bs rest i h hNM
  exact decodeS_widen_aux bs N M rest i hNM h
