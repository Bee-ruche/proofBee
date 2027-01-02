import Statements

theorem _root_.Statements.decode_s_rest.solution : type_of% @Statements.decode_s_rest := by
  intro N bs
  induction bs generalizing N with
  | nil =>
    intro rest i h
    simp only [Statements.decodeS] at h
    cases h
  | cons n bs ih =>
    intro rest i h
    rw [Statements.decodeS] at h
    by_cases h7 : 2 ^ 7 ≤ n
    · have h6 : ¬ n < 2 ^ 6 := by omega
      have h7' : ¬ n < 2 ^ 7 := by omega
      rw [if_neg h6, if_neg h7'] at h
      rw [List.dropWhile_cons, if_pos (decide_eq_true h7)]
      by_cases h8 : n < 2 ^ 8 ∧ N > 7
      · rw [if_pos h8] at h
        cases hd : Statements.decodeS (N - 7) bs with
        | none =>
          rw [hd] at h
          cases h
        | some p =>
          obtain ⟨j, r⟩ := p
          rw [hd] at h
          cases h
          exact ih (N - 7) _ j hd
      · rw [if_neg h8] at h
        cases h
    · have h7' : n < 2 ^ 7 := by omega
      have hf : ¬ (decide (2 ^ 7 ≤ n) = true) := by
        intro hc
        exact h7 (of_decide_eq_true hc)
      rw [List.dropWhile_cons, if_neg hf, List.tail_cons]
      by_cases h6 : n < 2 ^ 6
      · rw [if_pos h6] at h
        by_cases hr : n < 2 ^ (N - 1)
        · rw [if_pos hr] at h
          cases h
          rfl
        · rw [if_neg hr] at h
          cases h
      · rw [if_neg h6, if_pos h7'] at h
        by_cases hr : (n : Int) ≥ 2 ^ 7 - 2 ^ (N - 1)
        · rw [if_pos hr] at h
          cases h
          rfl
        · rw [if_neg hr] at h
          cases h
