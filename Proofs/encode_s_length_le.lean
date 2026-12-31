import Statements

/-- The encoder's loop, for any fuel: a value of `7 * (k + 1)` bits, signed, takes at most `k + 1` bytes. -/
theorem encodeSAux_length_le (fuel : Nat) : ∀ (k : Nat) (i : Int),
    -(2 : Int) ^ (7 * k + 6) ≤ i → i < (2 : Int) ^ (7 * k + 6) →
      (Statements.encodeSAux fuel i).length ≤ k + 1 := by
  induction fuel with
  | zero =>
    intro k i _ _
    simp [Statements.encodeSAux]
  | succ fuel ih =>
    intro k i h₁ h₂
    unfold Statements.encodeSAux
    split
    · simp
    · rename_i hout
      cases k with
      | zero => exact absurd ⟨h₁, h₂⟩ hout
      | succ k =>
        have hpow : (2 : Int) ^ (7 * (k + 1) + 6) = 2 ^ (7 * k + 6) * 128 := by
          rw [show 7 * (k + 1) + 6 = (7 * k + 6) + 7 by omega, Int.pow_add]
          rfl
        rw [hpow] at h₁ h₂
        have hrec := ih k (i / 2 ^ 7) (by omega) (by omega)
        simp only [List.length_cons]
        omega

theorem _root_.Statements.encode_s_length_le.solution : type_of% @Statements.encode_s_length_le := by
  intro i k hk h₁ h₂
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [show 7 * (m + 1) - 1 = 7 * m + 6 by omega] at h₁ h₂
  exact encodeSAux_length_le i.natAbs m i h₁ h₂
