import Statements

/-- The encoder's loop never gives the empty list. -/
theorem encodeSAux_length_pos (fuel : Nat) (i : Int) : 0 < (Statements.encodeSAux fuel i).length := by
  cases fuel with
  | zero => simp [Statements.encodeSAux]
  | succ fuel =>
    unfold Statements.encodeSAux
    split <;> simp

/-- The encoder's loop, for any fuel of at least `i.natAbs`: `k + 1` bytes are enough exactly for a signed value of
`7 * (k + 1)` bits. -/
theorem encodeSAux_length_iff (fuel : Nat) : ∀ (k : Nat) (i : Int), i.natAbs ≤ fuel →
    ((Statements.encodeSAux fuel i).length ≤ k + 1 ↔
      -(2 : Int) ^ (7 * k + 6) ≤ i ∧ i < (2 : Int) ^ (7 * k + 6)) := by
  have hbig : ∀ k : Nat, (64 : Int) ≤ 2 ^ (7 * k + 6) := by
    intro k
    have hpos : (0 : Int) < 2 ^ (7 * k) := Int.pow_pos (by decide)
    have hpow : (2 : Int) ^ (7 * k + 6) = 2 ^ (7 * k) * 64 := by
      rw [Int.pow_add]
      rfl
    omega
  induction fuel with
  | zero =>
    intro k i hi
    have hk := hbig k
    have hlen : (Statements.encodeSAux 0 i).length = 1 := by simp [Statements.encodeSAux]
    omega
  | succ fuel ih =>
    intro k i hi
    have hk := hbig k
    unfold Statements.encodeSAux
    split
    · simp only [List.length_cons, List.length_nil]
      omega
    · rename_i hout
      have hrec := encodeSAux_length_pos fuel (i / 2 ^ 7)
      simp only [List.length_cons]
      cases k with
      | zero =>
        have h6 : (2 : Int) ^ (7 * 0 + 6) = 64 := rfl
        rw [h6]
        omega
      | succ k =>
        have hpow : (2 : Int) ^ (7 * (k + 1) + 6) = 2 ^ (7 * k + 6) * 128 := by
          rw [show 7 * (k + 1) + 6 = (7 * k + 6) + 7 by omega, Int.pow_add]
          rfl
        have h := ih k (i / 2 ^ 7) (by omega)
        rw [hpow]
        omega

theorem _root_.Statements.encode_s_length_iff.solution : type_of% @Statements.encode_s_length_iff := by
  intro i k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [show 7 * (m + 1) - 1 = 7 * m + 6 by omega]
  exact encodeSAux_length_iff i.natAbs m i (Nat.le_refl _)
