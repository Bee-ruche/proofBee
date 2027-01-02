import Statements

/-- The encoder's loop never gives the empty list. -/
theorem addLen_pos (fuel : Nat) (i : Int) : 0 < (Statements.encodeSAux fuel i).length := by
  cases fuel with
  | zero => simp [Statements.encodeSAux]
  | succ fuel =>
    unfold Statements.encodeSAux
    split <;> simp

/-- The encoder's loop, for any fuel of at least `i.natAbs`: `k + 1` bytes are enough exactly for a signed value of
`7 * (k + 1)` bits. -/
theorem addLen_iff (fuel : Nat) : ∀ (k : Nat) (i : Int), i.natAbs ≤ fuel →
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
      have hrec := addLen_pos fuel (i / 2 ^ 7)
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

theorem _root_.Statements.encode_s_length_add.solution : type_of% @Statements.encode_s_length_add := by
  intro i j
  unfold Statements.encodeS
  have hi := addLen_pos i.natAbs i
  have hj := addLen_pos j.natAbs j
  -- `m + 1` is the length of the longer term: both terms are signed values of `7 * (m + 1)` bits.
  obtain ⟨m, hm⟩ : ∃ m, max (Statements.encodeSAux i.natAbs i).length (Statements.encodeSAux j.natAbs j).length = m + 1 :=
    ⟨max (Statements.encodeSAux i.natAbs i).length (Statements.encodeSAux j.natAbs j).length - 1, by omega⟩
  have bi := (addLen_iff i.natAbs m i (Nat.le_refl _)).mp (by omega)
  have bj := (addLen_iff j.natAbs m j (Nat.le_refl _)).mp (by omega)
  have hpow : (2 : Int) ^ (7 * (m + 1) + 6) = 2 ^ (7 * m + 6) * 128 := by
    rw [show 7 * (m + 1) + 6 = (7 * m + 6) + 7 by omega, Int.pow_add]
    rfl
  rw [hm]
  apply (addLen_iff (i + j).natAbs (m + 1) (i + j) (Nat.le_refl _)).mpr
  rw [hpow]
  omega
