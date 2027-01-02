import Statements

theorem decode_u_take_aux (bs : List Nat) : ∀ N : Nat, 0 < N →
    (Statements.decodeU N (bs.take ((N + 6) / 7))).map Prod.fst =
      (Statements.decodeU N bs).map Prod.fst := by
  induction bs with
  | nil => intro N _; rw [List.take_nil]
  | cons n rest ih =>
    intro N hN
    have hk : (N + 6) / 7 = (N - 1) / 7 + 1 := by omega
    rw [hk, List.take_succ_cons]
    unfold Statements.decodeU
    by_cases h1 : n < 2 ^ 7
    · rw [if_pos h1, if_pos h1]
      by_cases h2 : n < 2 ^ N
      · rw [if_pos h2, if_pos h2]; rfl
      · rw [if_neg h2, if_neg h2]
    · rw [if_neg h1, if_neg h1]
      by_cases h3 : n < 2 ^ 8 ∧ N > 7
      · rw [if_pos h3, if_pos h3]
        have hN7 : N > 7 := h3.2
        have hk' : (N - 1) / 7 = (N - 7 + 6) / 7 := by omega
        have h := ih (N - 7) (by omega)
        rw [← hk'] at h
        cases ha : Statements.decodeU (N - 7) (rest.take ((N - 1) / 7)) with
        | none =>
          cases hb : Statements.decodeU (N - 7) rest with
          | none => rfl
          | some q => rw [ha, hb] at h; cases h
        | some p =>
          cases hb : Statements.decodeU (N - 7) rest with
          | none => rw [ha, hb] at h; cases h
          | some q =>
            rw [ha, hb] at h
            have hpq : p.1 = q.1 := Option.some.inj h
            show some (2 ^ 7 * p.1 + (n - 2 ^ 7)) = some (2 ^ 7 * q.1 + (n - 2 ^ 7))
            rw [hpq]
      · rw [if_neg h3, if_neg h3]

theorem _root_.Statements.decode_u_take.solution : type_of% @Statements.decode_u_take := by
  intro N bs hN
  exact decode_u_take_aux bs N hN
