import Statements

/-- What the unsigned decoder accepts, it reads in one byte at least. -/
theorem decode_s_of_u_reads (bs : List Nat) : ∀ (N : Nat) (rest : List Nat) (n : Nat),
    Statements.decodeU N bs = some (n, rest) → rest.length < bs.length := by
  induction bs with
  | nil => intro N rest n h; simp [Statements.decodeU] at h
  | cons b tl ih =>
    intro N rest n h
    unfold Statements.decodeU at h
    split at h
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.2]
        simp
      · simp at h
    · split at h
      · split at h
        · rename_i m r hd
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          have := ih _ _ _ hd
          rw [← h.2]
          simp only [List.length_cons]
          omega
        · simp at h
      · simp at h

theorem decode_s_of_u_aux (bs : List Nat) : ∀ (N : Nat) (rest : List Nat) (n : Nat),
    Statements.decodeU N bs = some (n, rest) → n < 2 ^ (7 * (bs.length - rest.length) - 1) →
    Statements.decodeS (N + 1) bs = some ((n : Int), rest) := by
  induction bs with
  | nil => intro N rest n h; simp [Statements.decodeU] at h
  | cons b tl ih =>
    intro N rest n h hn
    unfold Statements.decodeU at h
    split at h
    · split at h
      · rename_i hb hN
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨h1, h2⟩ := h
        subst h1
        subst h2
        have hk : 7 * ((b :: tl).length - tl.length) - 1 = 6 := by
          simp only [List.length_cons]
          omega
        rw [hk] at hn
        unfold Statements.decodeS
        rw [if_pos hn, Nat.add_sub_cancel, if_pos hN]
      · simp at h
    · split at h
      · rename_i hb hc
        split at h
        · rename_i m r hd
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨h1, h2⟩ := h
          subst h1
          subst h2
          have hl := decode_s_of_u_reads _ _ _ _ hd
          have hk : 7 * ((b :: tl).length - r.length) - 1 = 7 + (7 * (tl.length - r.length) - 1) := by
            simp only [List.length_cons]
            omega
          rw [hk, Nat.pow_add] at hn
          have hm : m < 2 ^ (7 * (tl.length - r.length) - 1) := by omega
          have hs := ih _ _ _ hd hm
          have hN : N + 1 - 7 = N - 7 + 1 := by omega
          have h6 : ¬ b < 2 ^ 6 := by omega
          have h8 : b < 2 ^ 8 ∧ N + 1 > 7 := by omega
          unfold Statements.decodeS
          rw [if_neg h6, if_neg hb, if_pos h8, hN, hs]
          simp only [Option.some.injEq, Prod.mk.injEq, and_true]
          omega
        · simp at h
      · simp at h

theorem _root_.Statements.decode_s_of_u.solution : type_of% @Statements.decode_s_of_u := by
  intro N bs rest n h hn
  exact decode_s_of_u_aux bs N rest n h hn
