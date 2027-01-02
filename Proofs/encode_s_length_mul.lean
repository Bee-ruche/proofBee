import Statements

/-- The encoder's loop never gives the empty list. -/
theorem mulLen_pos (fuel : Nat) (i : Int) : 0 < (Statements.encodeSAux fuel i).length := by
  cases fuel with
  | zero => simp [Statements.encodeSAux]
  | succ fuel =>
    unfold Statements.encodeSAux
    split <;> simp

/-- The encoder's loop, for any fuel of at least `i.natAbs`: `k + 1` bytes are enough exactly for a signed value of
`7 * (k + 1)` bits. -/
theorem mulLen_iff (fuel : Nat) : ∀ (k : Nat) (i : Int), i.natAbs ≤ fuel →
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
      have hrec := mulLen_pos fuel (i / 2 ^ 7)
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

theorem _root_.Statements.encode_s_length_mul.solution : type_of% @Statements.encode_s_length_mul := by
  intro i j
  unfold Statements.encodeS
  have hi := mulLen_pos i.natAbs i
  have hj := mulLen_pos j.natAbs j
  obtain ⟨m, hm⟩ : ∃ m, (Statements.encodeSAux i.natAbs i).length = m + 1 :=
    ⟨(Statements.encodeSAux i.natAbs i).length - 1, by omega⟩
  obtain ⟨n, hn⟩ : ∃ n, (Statements.encodeSAux j.natAbs j).length = n + 1 :=
    ⟨(Statements.encodeSAux j.natAbs j).length - 1, by omega⟩
  have bi := (mulLen_iff i.natAbs m i (Nat.le_refl _)).mp (by omega)
  have bj := (mulLen_iff j.natAbs n j (Nat.le_refl _)).mp (by omega)
  have cast : ∀ e : Nat, (2 : Int) ^ e = ((2 ^ e : Nat) : Int) := fun e => by simp
  rw [cast] at bi bj
  have ai : i.natAbs ≤ 2 ^ (7 * m + 6) := by omega
  have aj : j.natAbs ≤ 2 ^ (7 * n + 6) := by omega
  -- The product is at most `2 ^ (7 * (m + n) + 12)` in absolute value, half the bound of `m + n + 2` bytes.
  have hmul := Nat.mul_le_mul ai aj
  rw [← Int.natAbs_mul] at hmul
  have hpos : 0 < 2 ^ (7 * m + 6) * 2 ^ (7 * n + 6) := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  have hpow : 2 ^ (7 * (m + n + 1) + 6) = 2 ^ (7 * m + 6) * 2 ^ (7 * n + 6) * 2 := by
    rw [← Nat.pow_add, ← Nat.pow_succ]
    congr 1
    omega
  rw [hm, hn, show m + 1 + (n + 1) = (m + n + 1) + 1 by omega]
  apply (mulLen_iff (i * j).natAbs (m + n + 1) (i * j) (Nat.le_refl _)).mpr
  rw [cast, hpow]
  generalize 2 ^ (7 * m + 6) * 2 ^ (7 * n + 6) = c at hmul hpos
  generalize i * j = p at hmul
  omega
