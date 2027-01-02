import Statements

/-- The encoder's loop never gives the empty list. -/
theorem powLen_pos (fuel : Nat) (i : Int) : 0 < (Statements.encodeSAux fuel i).length := by
  cases fuel with
  | zero => simp [Statements.encodeSAux]
  | succ fuel =>
    unfold Statements.encodeSAux
    split <;> simp

/-- The encoder's loop, for any fuel of at least `i.natAbs`: `k + 1` bytes are enough exactly for a signed value of
`7 * (k + 1)` bits. -/
theorem powLen_iff (fuel : Nat) : ∀ (k : Nat) (i : Int), i.natAbs ≤ fuel →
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
      have hrec := powLen_pos fuel (i / 2 ^ 7)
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

/-- A product takes at most the bytes of its two factors together. -/
theorem powLen_mul (i j : Int) :
    (Statements.encodeS (i * j)).length ≤ (Statements.encodeS i).length + (Statements.encodeS j).length := by
  unfold Statements.encodeS
  have hi := powLen_pos i.natAbs i
  have hj := powLen_pos j.natAbs j
  obtain ⟨m, hm⟩ : ∃ m, (Statements.encodeSAux i.natAbs i).length = m + 1 :=
    ⟨(Statements.encodeSAux i.natAbs i).length - 1, by omega⟩
  obtain ⟨n, hn⟩ : ∃ n, (Statements.encodeSAux j.natAbs j).length = n + 1 :=
    ⟨(Statements.encodeSAux j.natAbs j).length - 1, by omega⟩
  have bi := (powLen_iff i.natAbs m i (Nat.le_refl _)).mp (by omega)
  have bj := (powLen_iff j.natAbs n j (Nat.le_refl _)).mp (by omega)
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
  apply (powLen_iff (i * j).natAbs (m + n + 1) (i * j) (Nat.le_refl _)).mpr
  rw [cast, hpow]
  generalize 2 ^ (7 * m + 6) * 2 ^ (7 * n + 6) = c at hmul hpos
  generalize i * j = p at hmul
  omega

theorem _root_.Statements.encode_s_length_pow.solution : type_of% @Statements.encode_s_length_pow := by
  intro i k hk
  -- By induction on the exponent from 1: one more factor adds at most the bytes of the base.
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      rw [Int.pow_succ, Int.pow_zero, Int.one_mul]
      omega
    | succ k =>
      have h := ih (by omega)
      have hmul := powLen_mul (i ^ (k + 1)) i
      rw [Int.pow_succ, Nat.succ_mul]
      omega
