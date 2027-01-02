import Statements

theorem _root_.Statements.decode_u_rest.solution : type_of% @Statements.decode_u_rest := by
  intro N bs
  induction bs generalizing N with
  | nil =>
    intro rest n h
    simp [Statements.decodeU] at h
  | cons b bs ih =>
    intro rest n h
    unfold Statements.decodeU at h
    by_cases hb : b < 2 ^ 7
    · rw [if_pos hb] at h
      have hd : decide (2 ^ 7 ≤ b) = false := decide_eq_false (Nat.not_le.mpr hb)
      rw [List.dropWhile_cons, hd]
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        simp only [Bool.false_eq_true, if_false, List.tail_cons]
        exact h.2.symm
      · cases h
    · rw [if_neg hb] at h
      have hd : decide (2 ^ 7 ≤ b) = true := decide_eq_true (Nat.not_lt.mp hb)
      rw [List.dropWhile_cons, hd]
      split at h
      · split at h
        · rename_i m rest' heq
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          simp only [if_true]
          rw [← h.2]
          exact ih _ _ _ heq
        · cases h
      · cases h
