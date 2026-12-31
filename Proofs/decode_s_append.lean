import Statements

theorem _root_.Statements.decode_s_append.solution : type_of% @Statements.decode_s_append := by
  intro N bs extra rest i h
  induction bs generalizing N rest i with
  | nil => simp [Statements.decodeS] at h
  | cons n tl ih =>
    rw [Statements.decodeS] at h
    rw [List.cons_append, Statements.decodeS]
    rcases Nat.lt_or_ge n (2 ^ 6) with h1 | h1
    rw [if_pos h1] at h
    rw [if_pos h1]
    rcases Nat.lt_or_ge n (2 ^ (N - 1)) with h2 | h2
    rw [if_pos h2] at h
    rw [if_pos h2]
    cases h
    rfl
    rw [if_neg (Nat.not_lt.mpr h2)] at h
    cases h
    rw [if_neg (Nat.not_lt.mpr h1)] at h
    rw [if_neg (Nat.not_lt.mpr h1)]
    rcases Nat.lt_or_ge n (2 ^ 7) with h3 | h3
    rw [if_pos h3] at h
    rw [if_pos h3]
    rcases Classical.em ((n : Int) ≥ 2 ^ 7 - 2 ^ (N - 1)) with h4 | h4
    rw [if_pos h4] at h
    rw [if_pos h4]
    cases h
    rfl
    rw [if_neg h4] at h
    cases h
    rw [if_neg (Nat.not_lt.mpr h3)] at h
    rw [if_neg (Nat.not_lt.mpr h3)]
    rcases Classical.em (n < 2 ^ 8 ∧ N > 7) with h5 | h5
    rw [if_pos h5] at h
    rw [if_pos h5]
    generalize hd : Statements.decodeS (N - 7) tl = r at h
    rcases r with _ | ⟨j, r'⟩
    cases h
    rw [ih (N - 7) r' j hd]
    cases h
    rfl
    rw [if_neg h5] at h
    cases h
