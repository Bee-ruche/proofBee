import Statements

/-- The signed decoder reads at least one byte. -/
theorem dsn_reads (bs : List Nat) : ∀ (M : Nat) (rest : List Nat) (i : Int),
    Statements.decodeS M bs = some (i, rest) → rest.length < bs.length := by
  induction bs with
  | nil => intro M rest i h; simp [Statements.decodeS] at h
  | cons n t ih =>
    intro M rest i h
    simp only [Statements.decodeS] at h
    split at h
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.2]; simp
      · simp at h
    · split at h
      · split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.2]; simp
        · simp at h
      · split at h
        · split at h
          · rename_i j r hj
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            have hr := ih _ _ _ hj
            rw [← h.2]
            simp only [List.length_cons]
            omega
          · simp at h
        · simp at h

theorem dsn_main (bs : List Nat) : ∀ (N M : Nat) (rest : List Nat) (i : Int),
    Statements.decodeS M bs = some (i, rest) → -2 ^ (N - 1) ≤ i → i < 2 ^ (N - 1) →
    bs.length ≤ rest.length + (N + 6) / 7 → Statements.decodeS N bs = some (i, rest) := by
  induction bs with
  | nil => intro N M rest i h; simp [Statements.decodeS] at h
  | cons n t ih =>
    intro N M rest i h h₁ h₂ hl
    simp only [Statements.decodeS] at h
    simp only [Statements.decodeS]
    split at h
    · rename_i c1
      rw [if_pos c1]
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨hi, hr⟩ := h
        subst hi
        subst hr
        have hn : n < 2 ^ (N - 1) := by exact_mod_cast h₂
        rw [if_pos hn]
      · simp at h
    · rename_i c1
      rw [if_neg c1]
      split at h
      · rename_i c2
        rw [if_pos c2]
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨hi, hr⟩ := h
          subst hi
          subst hr
          have hn : (n : Int) ≥ 2 ^ 7 - 2 ^ (N - 1) := by omega
          rw [if_pos hn]
        · simp at h
      · rename_i c2
        rw [if_neg c2]
        split at h
        · rename_i c3
          split at h
          · rename_i j r hj
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨hi, hr⟩ := h
            subst hr
            have hlen := dsn_reads _ _ _ _ hj
            simp only [List.length_cons] at hl
            have hN : N > 7 := by omega
            have hp : (2 : Int) ^ (N - 1) = 2 ^ (N - 7 - 1) * 2 ^ 7 := by
              rw [← Int.pow_add]
              congr 1
              omega
            rw [hp] at h₁ h₂
            generalize hP : (2 : Int) ^ (N - 7 - 1) = P at h₁ h₂
            have hj₁ : -2 ^ (N - 7 - 1) ≤ j := by rw [hP]; omega
            have hj₂ : j < 2 ^ (N - 7 - 1) := by rw [hP]; omega
            have hrec := ih (N - 7) _ _ _ hj hj₁ hj₂ (by omega)
            rw [if_pos ⟨c3.1, hN⟩, hrec]
            simp only [hi]
          · simp at h
        · simp at h

theorem _root_.Statements.decode_s_narrow.solution : type_of% @Statements.decode_s_narrow := by
  intro N M bs rest i h h₁ h₂ hl
  exact dsn_main bs N M rest i h h₁ h₂ hl
