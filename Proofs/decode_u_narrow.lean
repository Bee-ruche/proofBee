import Statements

/-- The decoder reads at least one byte. -/
theorem decodeU_narrow_consumes : ∀ (bs : List Nat) (N : Nat) (rest : List Nat) (n : Nat),
    Statements.decodeU N bs = some (n, rest) → rest.length < bs.length := by
  intro bs
  induction bs with
  | nil =>
    intro N rest n h
    simp [Statements.decodeU] at h
  | cons b r ih =>
    intro N rest n h
    unfold Statements.decodeU at h
    split at h
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.2]
        simp
      · exact absurd h (by simp)
    · split at h
      · split at h
        · rename_i m r' hd
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          have h1 := ih _ _ _ hd
          rw [← h.2]
          simp only [List.length_cons]
          omega
        · exact absurd h (by simp)
      · exact absurd h (by simp)

theorem decodeU_narrow_aux : ∀ (bs : List Nat) (N M : Nat) (rest : List Nat) (n : Nat),
    Statements.decodeU M bs = some (n, rest) → n < 2 ^ N →
    bs.length ≤ rest.length + (N + 6) / 7 → Statements.decodeU N bs = some (n, rest) := by
  intro bs
  induction bs with
  | nil =>
    intro N M rest n h
    simp [Statements.decodeU] at h
  | cons b r ih =>
    intro N M rest n h hn hl
    unfold Statements.decodeU at h
    unfold Statements.decodeU
    split at h
    · rename_i hb
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rw [if_pos hb, h.1, h.2, if_pos hn]
      · exact absurd h (by simp)
    · rename_i hb
      split at h
      · rename_i hc
        split at h
        · rename_i m r' hd
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨h1, h2⟩ := h
          subst h2
          have hlt := decodeU_narrow_consumes _ _ _ _ hd
          simp only [List.length_cons] at hl
          have hN : N > 7 := by omega
          have hp : 2 ^ N = 2 ^ 7 * 2 ^ (N - 7) := by
            have he : 7 + (N - 7) = N := by omega
            rw [← Nat.pow_add, he]
          have hm : m < 2 ^ (N - 7) := by
            rw [hp] at hn
            generalize 2 ^ (N - 7) = K at hn
            omega
          have hr := ih (N - 7) (M - 7) r' m hd hm (by omega)
          rw [if_neg hb, if_pos ⟨hc.1, hN⟩, hr]
          simp only [h1]
        · exact absurd h (by simp)
      · exact absurd h (by simp)

theorem _root_.Statements.decode_u_narrow.solution : type_of% @Statements.decode_u_narrow := by
  intro N M bs rest n h hn hl
  exact decodeU_narrow_aux bs N M rest n h hn hl
