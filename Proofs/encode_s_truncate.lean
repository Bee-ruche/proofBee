import Statements

/-- The balanced remainder by `2 ^ 7 * (2 * h)`: that of the quotient by `2 ^ 7`, then the low seven bits. -/
theorem truncate_bmod (i : Int) (h : Nat) (hh : 0 < h) :
    Int.bmod i (2 ^ 7 * (2 * h)) = 2 ^ 7 * Int.bmod (i / 2 ^ 7) (2 * h) + i % 2 ^ 7 := by
  have hq : i % (128 * (2 * (h : Int))) = 128 * ((i / 128) % (2 * (h : Int))) + i % 128 := by
    have h1 := Int.emod_add_mul_ediv i 128
    have h2 := Int.emod_add_mul_ediv (i / 128) (2 * (h : Int))
    have h3 := Int.emod_nonneg (i / 128) (show (2 * (h : Int)) ≠ 0 by omega)
    have h4 := Int.emod_lt_of_pos (i / 128) (show 0 < (2 * (h : Int)) by omega)
    have h5 : i = (128 * ((i / 128) % (2 * (h : Int))) + i % 128)
        + 128 * (2 * (h : Int)) * (i / 128 / (2 * (h : Int))) := by
      rw [Int.mul_assoc]
      omega
    have h6 : i % (128 * (2 * (h : Int))) = ((128 * ((i / 128) % (2 * (h : Int))) + i % 128)
        + 128 * (2 * (h : Int)) * (i / 128 / (2 * (h : Int)))) % (128 * (2 * (h : Int))) :=
      congrArg (· % (128 * (2 * (h : Int)))) h5
    rw [h6, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have h3 := Int.emod_nonneg (i / 128) (show (2 * (h : Int)) ≠ 0 by omega)
  have hc : ((2 ^ 7 * (2 * h) : Nat) : Int) = 128 * (2 * (h : Int)) := by omega
  have hd : ((2 * h : Nat) : Int) = 2 * (h : Int) := by omega
  have h7 : (2 : Int) ^ 7 = 128 := rfl
  unfold Int.bmod
  simp only [hc, hd, h7, hq]
  generalize (i / 128) % (2 * (h : Int)) = r at *
  split <;> split <;> omega

/-- The statement on the encoder's loop, for any fuel of at least `i.natAbs`. -/
theorem truncate_aux (k : Nat) : ∀ (fuel : Nat) (i : Int), i.natAbs ≤ fuel →
    k < (Statements.encodeSAux fuel i).length →
    Statements.Bs (7 * (k + 1))
      ((Statements.encodeSAux fuel i).take k ++ [(i / 2 ^ (7 * k) % 2 ^ 7).toNat])
      (Int.bmod i (2 ^ (7 * (k + 1)))) := by
  induction k with
  | zero =>
    intro fuel i _ _
    have h0 : i / 2 ^ (7 * 0) = i := by simp
    have hb : Int.bmod i (2 ^ (7 * (0 + 1))) = if i % 128 < 64 then i % 128 else i % 128 - 128 := rfl
    rw [h0, hb, List.take_zero, List.nil_append]
    have hn : ((i % 2 ^ 7).toNat : Int) = i % 128 := by omega
    split
    · rw [← hn]
      exact Statements.Bs.pos (by omega) (by simp only [Nat.zero_add, Nat.mul_one]; omega)
    · rw [← hn]
      exact Statements.Bs.neg (by omega) (by omega) (by simp only [Nat.zero_add, Nat.mul_one]; omega)
  | succ k ih =>
    intro fuel i hi hk
    cases fuel with
    | zero => simp [Statements.encodeSAux] at hk
    | succ fuel =>
      unfold Statements.encodeSAux at hk
      unfold Statements.encodeSAux
      split at hk
      · simp at hk
      · rename_i hout
        rw [if_neg hout]
        have hrec := ih fuel (i / 2 ^ 7) (by omega) (by simpa using hk)
        have hdiv : i / 2 ^ (7 * (k + 1)) = i / 2 ^ 7 / 2 ^ (7 * k) := by
          rw [show 7 * (k + 1) = 7 + 7 * k by omega, Int.pow_add,
            Int.ediv_ediv_of_nonneg (by decide)]
        have hpow : 2 ^ (7 * (k + 1 + 1)) = 2 ^ 7 * (2 * 2 ^ (7 * k + 6)) := by
          rw [show 7 * (k + 1 + 1) = 7 + (1 + (7 * k + 6)) by omega, Nat.pow_add, Nat.pow_add 2 1]
        have hpow' : 2 ^ (7 * (k + 1)) = 2 * 2 ^ (7 * k + 6) := by
          rw [show 7 * (k + 1) = 1 + (7 * k + 6) by omega, Nat.pow_add]
        rw [hpow'] at hrec
        rw [hdiv, hpow, truncate_bmod i _ (Nat.pow_pos (by decide)), List.take_succ_cons, List.cons_append]
        have hv : i % 2 ^ 7 = (((i % 2 ^ 7).toNat + 2 ^ 7 : Nat) : Int) - 2 ^ 7 := by omega
        have hm := Statements.Bs.more (N := 7 * (k + 1 + 1)) (n := (i % 2 ^ 7).toNat + 2 ^ 7)
          (by omega) (by omega) (by omega) hrec
        rw [← hv] at hm
        exact hm

theorem _root_.Statements.encode_s_truncate.solution : type_of% @Statements.encode_s_truncate := by
  intro i k h
  exact truncate_aux k i.natAbs i (Nat.le_refl _) h
