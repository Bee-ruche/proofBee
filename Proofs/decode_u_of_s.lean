import Statements

/-- The unsigned decoder agrees with the signed one where the signed value is a natural number: on a last byte the
signed bound `2 ^ (N - 1)` is within `2 ^ N`, and a continued value is not negative only when its tail's is not. -/
theorem decode_u_of_s_aux (bs : List Nat) : ∀ (N : Nat) (rest : List Nat) (k : Nat),
    Statements.decodeS N bs = some ((k : Int), rest) → Statements.decodeU N bs = some (k, rest) := by
  induction bs with
  | nil =>
    intro N rest k h
    simp [Statements.decodeS] at h
  | cons n tl ih =>
    intro N rest k h
    rw [Statements.decodeS] at h
    rw [Statements.decodeU]
    by_cases h6 : n < 2 ^ 6
    · rw [if_pos h6] at h
      by_cases hb : n < 2 ^ (N - 1)
      · rw [if_pos hb] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨h1, h2⟩ := h
        have hk : n = k := by omega
        have hp : 2 ^ (N - 1) ≤ 2 ^ N := Nat.pow_le_pow_right (by decide) (Nat.sub_le N 1)
        rw [if_pos (by omega : n < 2 ^ 7), if_pos (Nat.lt_of_lt_of_le hb hp), hk, h2]
      · rw [if_neg hb] at h
        cases h
    · rw [if_neg h6] at h
      by_cases h7 : n < 2 ^ 7
      · rw [if_pos h7] at h
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          omega
        · cases h
      · rw [if_neg h7] at h
        rw [if_neg h7]
        by_cases h8 : n < 2 ^ 8 ∧ N > 7
        · rw [if_pos h8] at h
          rw [if_pos h8]
          cases hd : Statements.decodeS (N - 7) tl with
          | none =>
            rw [hd] at h
            cases h
          | some p =>
            obtain ⟨i, r⟩ := p
            rw [hd] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨h1, h2⟩ := h
            have hi : i = ((i.toNat : Nat) : Int) := by omega
            rw [hi] at hd
            rw [ih (N - 7) r i.toNat hd]
            simp only [Option.some.injEq, Prod.mk.injEq]
            exact ⟨by omega, h2⟩
        · rw [if_neg h8] at h
          cases h

theorem _root_.Statements.decode_u_of_s.solution : type_of% @Statements.decode_u_of_s := by
  intro N bs rest n h
  exact decode_u_of_s_aux bs N rest n h
