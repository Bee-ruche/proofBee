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

/-- Powers of two in the integers, compared by their exponents. -/
theorem two_pow_le_int (a b : Nat) (h : a ≤ b) : (2 : Int) ^ a ≤ 2 ^ b := by
  have hn : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) h
  exact_mod_cast hn

theorem _root_.Statements.encode_s_length_max.solution : type_of% @Statements.encode_s_length_max := by
  intro N hN
  obtain ⟨m, hm⟩ : ∃ m, (N + 6) / 7 = m + 1 := ⟨(N + 6) / 7 - 1, by omega⟩
  rw [hm]
  have hpos : (0 : Int) < 2 ^ (N - 1) := Int.pow_pos (by decide)
  unfold Statements.encodeS
  generalize hi : -(2 : Int) ^ (N - 1) = i
  have hlen := encodeSAux_length_pos i.natAbs i
  -- `m + 1` bytes are enough: `N - 1 ≤ 7 * m + 6`.
  have hup : (Statements.encodeSAux i.natAbs i).length ≤ m + 1 := by
    have hle := two_pow_le_int (N - 1) (7 * m + 6) (by omega)
    exact (encodeSAux_length_iff i.natAbs m i (Nat.le_refl _)).mpr ⟨by omega, by omega⟩
  -- `m` bytes are not: `7 * (m - 1) + 7 ≤ N - 1`.
  cases m with
  | zero => omega
  | succ p =>
    have hlow : ¬ (Statements.encodeSAux i.natAbs i).length ≤ p + 1 := by
      intro h
      have hr := (encodeSAux_length_iff i.natAbs p i (Nat.le_refl _)).mp h
      have hle := two_pow_le_int (7 * p + 6 + 1) (N - 1) (by omega)
      have hpp : (0 : Int) < 2 ^ (7 * p + 6) := Int.pow_pos (by decide)
      rw [Int.pow_succ] at hle
      omega
    omega
