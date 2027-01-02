import Statements

theorem _root_.Statements.decode_s_none_append.solution : type_of% @Statements.decode_s_none_append := by
  intro N bs extra b hb hl h
  induction bs generalizing N with
  | nil => cases hb
  | cons n rest ih =>
    rw [List.cons_append]
    unfold Statements.decodeS at h
    unfold Statements.decodeS
    by_cases h6 : n < 2 ^ 6
    · rw [if_pos h6] at h
      rw [if_pos h6]
      by_cases hv : n < 2 ^ (N - 1)
      · rw [if_pos hv] at h
        cases h
      · rw [if_neg hv]
    · rw [if_neg h6] at h
      rw [if_neg h6]
      by_cases h7 : n < 2 ^ 7
      · rw [if_pos h7] at h
        rw [if_pos h7]
        by_cases hv : (n : Int) ≥ 2 ^ 7 - 2 ^ (N - 1)
        · rw [if_pos hv] at h
          cases h
        · rw [if_neg hv]
      · rw [if_neg h7] at h
        rw [if_neg h7]
        by_cases h8 : n < 2 ^ 8 ∧ N > 7
        · rw [if_pos h8] at h
          rw [if_pos h8]
          have hr : b ∈ rest := by
            rcases List.mem_cons.mp hb with e | e
            · exact absurd (e ▸ hl) h7
            · exact e
          have hd : Statements.decodeS (N - 7) rest = none := by
            cases hc : Statements.decodeS (N - 7) rest with
            | none => rfl
            | some p =>
              rw [hc] at h
              cases h
          rw [ih (N - 7) hr hd]
        · rw [if_neg h8]
