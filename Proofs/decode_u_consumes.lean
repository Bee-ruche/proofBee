import Statements

/-- The bounds, by induction on the input: a last byte reads one byte; a continuation byte adds one to what the
decoder reads for `N - 7`, and `N > 7` there. -/
theorem decode_u_consumes_aux (bs : List Nat) : ∀ (N : Nat) (rest : List Nat) (n : Nat), 0 < N →
    Statements.decodeU N bs = some (n, rest) →
    rest.length < bs.length ∧ bs.length ≤ rest.length + (N + 6) / 7 := by
  induction bs with
  | nil =>
    intro N rest n hN h
    simp [Statements.decodeU] at h
  | cons b t ih =>
    intro N rest n hN h
    unfold Statements.decodeU at h
    rcases Nat.lt_or_ge b (2 ^ 7) with hb | hb
    rw [if_pos hb] at h
    rcases Nat.lt_or_ge b (2 ^ N) with hn | hn
    rw [if_pos hn] at h
    injection h with h
    injection h with h1 h2
    subst h2
    rw [List.length_cons]
    omega
    rw [if_neg (Nat.not_lt.mpr hn)] at h
    exact nomatch h
    rw [if_neg (Nat.not_lt.mpr hb)] at h
    rcases Classical.em (b < 2 ^ 8 ∧ N > 7) with hc | hc
    rw [if_pos hc] at h
    have h7 : 7 < N := hc.right
    generalize hr : Statements.decodeU (N - 7) t = r at h
    cases r with
    | none => exact nomatch h
    | some p =>
      injection h with h
      injection h with h1 h2
      have := ih (N - 7) p.snd p.fst (by omega) hr
      rw [h2] at this
      rw [List.length_cons]
      omega
    rw [if_neg hc] at h
    exact nomatch h

theorem _root_.Statements.decode_u_consumes.solution : type_of% @Statements.decode_u_consumes :=
  fun N bs rest n hN h => decode_u_consumes_aux bs N rest n hN h
