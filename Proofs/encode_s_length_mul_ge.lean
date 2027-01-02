import Statements

/-- The encoder's loop never gives the empty list. -/
theorem mulGe_pos (fuel : Nat) (i : Int) : 0 < (Statements.encodeSAux fuel i).length := by
  cases fuel with
  | zero => simp [Statements.encodeSAux]
  | succ fuel =>
    unfold Statements.encodeSAux
    split <;> simp

/-- The encoder's loop, for any fuel of at least `i.natAbs`: `k + 1` bytes are enough exactly for a signed value of
`7 * (k + 1)` bits. -/
theorem mulGe_iff (fuel : Nat) : ∀ (k : Nat) (i : Int), i.natAbs ≤ fuel →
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
      have hrec := mulGe_pos fuel (i / 2 ^ 7)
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

/-- A value other than 0 that takes `m + 1` bytes is at least half of `2 ^ (7 * m)` in absolute value. -/
theorem mulGe_lower (i : Int) (hi : i ≠ 0) (m : Nat) (hm : (Statements.encodeS i).length = m + 1) :
    2 ^ (7 * m) ≤ 2 * i.natAbs := by
  unfold Statements.encodeS at hm
  cases m with
  | zero =>
    have h0 : 2 ^ (7 * 0) = 1 := rfl
    omega
  | succ k =>
    have hout := mt (mulGe_iff i.natAbs k i (Nat.le_refl _)).mpr (by omega)
    have cast : (2 : Int) ^ (7 * k + 6) = ((2 ^ (7 * k + 6) : Nat) : Int) := by simp
    have hpow : 2 ^ (7 * (k + 1)) = 2 ^ (7 * k + 6) * 2 := by
      rw [← Nat.pow_succ]
      congr 1
    rw [cast] at hout
    rw [hpow]
    omega

/-- A value that takes `p + 1` bytes is at most `2 ^ (7 * p + 6)` in absolute value. -/
theorem mulGe_upper (i : Int) (p : Nat) (hp : (Statements.encodeS i).length = p + 1) :
    i.natAbs ≤ 2 ^ (7 * p + 6) := by
  unfold Statements.encodeS at hp
  have hin := (mulGe_iff i.natAbs p i (Nat.le_refl _)).mp (by omega)
  have cast : (2 : Int) ^ (7 * p + 6) = ((2 ^ (7 * p + 6) : Nat) : Int) := by simp
  rw [cast] at hin
  omega

/-- The number of bytes, as a successor. -/
theorem mulGe_succ (i : Int) : ∃ m, (Statements.encodeS i).length = m + 1 := by
  have h := mulGe_pos i.natAbs i
  exact ⟨(Statements.encodeS i).length - 1, by unfold Statements.encodeS; omega⟩

theorem _root_.Statements.encode_s_length_mul_ge.solution : type_of% @Statements.encode_s_length_mul_ge := by
  intro i j hi hj
  obtain ⟨m, hm⟩ := mulGe_succ i
  obtain ⟨n, hn⟩ := mulGe_succ j
  obtain ⟨p, hp⟩ := mulGe_succ (i * j)
  have hmul := Nat.mul_le_mul (mulGe_lower i hi m hm) (mulGe_lower j hj n hn)
  have hup := mulGe_upper (i * j) p hp
  rw [Nat.mul_mul_mul_comm, ← Int.natAbs_mul, ← Nat.pow_add] at hmul
  -- `2 ^ (7 * m + 7 * n)` is at most four times the product, itself at most `2 ^ (7 * p + 6)`.
  have hpow : 2 ^ (7 * p + 8) = 2 * 2 * 2 ^ (7 * p + 6) := by
    rw [show 7 * p + 8 = 2 + (7 * p + 6) by omega, Nat.pow_add]
  have hle : 2 ^ (7 * m + 7 * n) ≤ 2 ^ (7 * p + 8) := by
    rw [hpow]
    exact Nat.le_trans hmul (Nat.mul_le_mul_left _ hup)
  have hexp := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1 hle
  omega
