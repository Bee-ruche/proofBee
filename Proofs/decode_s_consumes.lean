import Statements

/-- The bound for every width and every result, by induction on the bytes: each test of `decodeS` either stops after
one byte or reads the rest at a width smaller by seven. -/
theorem decode_s_consumes_aux (bs : List Nat) : ∀ (N : Nat) (rest : List Nat) (i : Int), 0 < N →
    Statements.decodeS N bs = some (i, rest) →
    rest.length < bs.length ∧ bs.length ≤ rest.length + (N + 6) / 7 := by
  induction bs with
  | nil =>
    intro N rest i hN h
    simp only [Statements.decodeS] at h
    exact nomatch h
  | cons b tl ih =>
    intro N rest i hN h
    have one : tl = rest → rest.length < (b :: tl).length ∧ (b :: tl).length ≤ rest.length + (N + 6) / 7 := by
      intro e
      subst e
      simp only [List.length_cons]
      omega
    unfold Statements.decodeS at h
    rcases Nat.lt_or_ge b (2 ^ 6) with h6 | h6
    rw [if_pos h6] at h
    rcases Nat.lt_or_ge b (2 ^ (N - 1)) with hb | hb
    rw [if_pos hb] at h
    injection h with h
    injection h with _ h
    exact one h
    rw [if_neg (Nat.not_lt.mpr hb)] at h
    exact nomatch h
    rw [if_neg (Nat.not_lt.mpr h6)] at h
    rcases Nat.lt_or_ge b (2 ^ 7) with h7 | h7
    rw [if_pos h7] at h
    rcases Classical.em ((b : Int) ≥ 2 ^ 7 - 2 ^ (N - 1)) with hb | hb
    rw [if_pos hb] at h
    injection h with h
    injection h with _ h
    exact one h
    rw [if_neg hb] at h
    exact nomatch h
    rw [if_neg (Nat.not_lt.mpr h7)] at h
    rcases Classical.em (b < 2 ^ 8 ∧ N > 7) with hc | hc
    rw [if_pos hc] at h
    generalize hr : Statements.decodeS (N - 7) tl = r at h
    cases r with
    | none => exact nomatch h
    | some p =>
      have h' := Option.some.inj h
      have e : p.snd = rest := congrArg Prod.snd h'
      have hN7 := hc.right
      have k := ih (N - 7) p.snd p.fst (by omega) hr
      rw [e] at k
      simp only [List.length_cons]
      omega
    rw [if_neg hc] at h
    exact nomatch h

theorem _root_.Statements.decode_s_consumes.solution : type_of% @Statements.decode_s_consumes := by
  intro N bs rest i hN h
  exact decode_s_consumes_aux bs N rest i hN h
