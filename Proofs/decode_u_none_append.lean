import Statements

theorem _root_.Statements.decode_u_none_append.solution : type_of% @Statements.decode_u_none_append := by
  intro N bs extra b hb hl h
  induction bs generalizing N with
  | nil => cases hb
  | cons n rest ih =>
    rw [List.cons_append, Statements.decodeU]
    rw [Statements.decodeU] at h
    by_cases h7 : n < 2 ^ 7
    · rw [if_pos h7] at h
      rw [if_pos h7]
      by_cases hN : n < 2 ^ N
      · rw [if_pos hN] at h
        cases h
      · rw [if_neg hN]
    · rw [if_neg h7] at h
      rw [if_neg h7]
      by_cases h8 : n < 2 ^ 8 ∧ N > 7
      · rw [if_pos h8] at h
        rw [if_pos h8]
        have hr : b ∈ rest := by
          rcases List.mem_cons.mp hb with e | e
          · exact absurd (e ▸ hl) h7
          · exact e
        cases hd : Statements.decodeU (N - 7) rest with
        | none => rw [ih (N - 7) hr hd]
        | some p =>
          rw [hd] at h
          cases h
      · rw [if_neg h8]
