import Statements

/-- With fuel enough, an encoding has `m + 1` bytes at most exactly for the signed values of `7 * m + 7` bits. -/
theorem encodeSAux_length_le_iff (fuel : Nat) : ∀ (i : Int) (m X : Nat), X = 2 ^ (7 * m + 6) → i.natAbs ≤ fuel →
    ((Statements.encodeSAux fuel i).length ≤ m + 1 ↔ -(X : Int) ≤ i ∧ i < (X : Int)) := by
  induction fuel with
  | zero =>
    intro i m X hX hi
    have hpos : 0 < X := by rw [hX]; exact Nat.pow_pos (by decide)
    simp only [Statements.encodeSAux, List.length_cons, List.length_nil]
    omega
  | succ fuel ih =>
    intro i m X hX hi
    have h64 : 64 ≤ X := by
      rw [hX, Nat.pow_add]
      have : 0 < 2 ^ (7 * m) := Nat.pow_pos (by decide)
      omega
    simp only [Statements.encodeSAux]
    split
    · simp only [List.length_cons, List.length_nil]
      omega
    · rename_i hout
      simp only [List.length_cons]
      have hfuel : (i / 2 ^ 7).natAbs ≤ fuel := by omega
      cases m with
      | zero =>
        have h := ih (i / 2 ^ 7) 0 64 (by decide) hfuel
        have hne : 0 < (Statements.encodeSAux fuel (i / 2 ^ 7)).length := by
          cases fuel with
          | zero => simp [Statements.encodeSAux]
          | succ f => simp only [Statements.encodeSAux]; split <;> simp
        have hX' : X = 64 := by rw [hX]
        omega
      | succ m =>
        have h := ih (i / 2 ^ 7) m (2 ^ (7 * m + 6)) rfl hfuel
        have hX' : X = 2 ^ (7 * m + 6) * 128 := by
          rw [hX, show 7 * (m + 1) + 6 = (7 * m + 6) + 7 by omega, Nat.pow_add]
        generalize 2 ^ (7 * m + 6) = Y at h hX'
        omega

/-- The same for the encoder itself. -/
theorem encodeS_length_le_iff (i : Int) (m X : Nat) (hX : X = 2 ^ (7 * m + 6)) :
    (Statements.encodeS i).length ≤ m + 1 ↔ -(X : Int) ≤ i ∧ i < (X : Int) :=
  encodeSAux_length_le_iff i.natAbs i m X hX (Nat.le_refl _)

theorem encodeS_length_pos (i : Int) : 0 < (Statements.encodeS i).length := by
  unfold Statements.encodeS
  cases i.natAbs with
  | zero => simp [Statements.encodeSAux]
  | succ f => simp only [Statements.encodeSAux]; split <;> simp

theorem _root_.Statements.encode_s_length_quotient.solution : type_of% @Statements.encode_s_length_quotient := by
  intro i j hj
  obtain ⟨p, hp⟩ : ∃ p, (Statements.encodeS (i / j)).length = p + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (encodeS_length_pos _)).symm⟩
  obtain ⟨r, hr⟩ : ∃ r, (Statements.encodeS j).length = r + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (encodeS_length_pos _)).symm⟩
  have hq := (encodeS_length_le_iff (i / j) p _ rfl).1 (Nat.le_of_eq hp)
  have hd := (encodeS_length_le_iff j r _ rfl).1 (Nat.le_of_eq hr)
  have hP : 0 < 2 ^ (7 * p + 6) := Nat.pow_pos (by decide)
  have hpow : 2 * (2 ^ (7 * p + 6) * 2 ^ (7 * r + 6)) = 2 ^ (7 * (p + r + 1) + 6) := by
    rw [← Nat.pow_add, show 7 * (p + r + 1) + 6 = (7 * p + 6 + (7 * r + 6)) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hgoal := encodeS_length_le_iff i (p + r + 1) _ hpow
  rw [hp, hr, show p + 1 + (r + 1) = p + r + 1 + 1 by omega]
  apply hgoal.2
  generalize 2 ^ (7 * p + 6) = P at *
  generalize 2 ^ (7 * r + 6) = R at *
  have hmul : (j * (i / j)).natAbs ≤ P * R := by
    rw [Int.natAbs_mul, Nat.mul_comm]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hR : R ≤ P * R := Nat.le_mul_of_pos_left R hP
  have hdiv := Int.mul_ediv_add_emod i j
  have h0 := Int.emod_nonneg i hj
  have h1 : i % j < (j.natAbs : Int) := by
    have := Int.emod_lt i hj
    omega
  generalize P * R = Y at *
  generalize j * (i / j) = t at *
  generalize i % j = s at *
  omega
