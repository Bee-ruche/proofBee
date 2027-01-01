import Statements

theorem encodeSAux_length_pos (f : Nat) (i : Int) : 0 < (Statements.encodeSAux f i).length := by
  cases f with
  | zero => exact Nat.zero_lt_one
  | succ f =>
    unfold Statements.encodeSAux
    split <;> exact Nat.succ_pos _

/-- A one-byte encoding has the low seven bits of `i` alone. -/
theorem single_digit (i : Int) (k : Nat) (h : k < [(i % 2 ^ 7).toNat].length) :
    [(i % 2 ^ 7).toNat][k]? =
      some ((i / 2 ^ (7 * k) % 2 ^ 7).toNat + if k + 1 < [(i % 2 ^ 7).toNat].length then 2 ^ 7 else 0) := by
  have hk : k = 0 := Nat.lt_one_iff.mp h
  subst hk
  have hn : ¬ 0 + 1 < [(i % 2 ^ 7).toNat].length := Nat.lt_irrefl 1
  rw [if_neg hn, Nat.mul_zero, Int.pow_zero, Int.ediv_one]
  rfl

/-- The statement for the loop; it holds whatever the fuel. -/
theorem encodeSAux_digit (f : Nat) : ∀ (i : Int) (k : Nat), k < (Statements.encodeSAux f i).length →
    (Statements.encodeSAux f i)[k]? =
      some ((i / 2 ^ (7 * k) % 2 ^ 7).toNat +
        if k + 1 < (Statements.encodeSAux f i).length then 2 ^ 7 else 0) := by
  induction f with
  | zero =>
    intro i k h
    exact single_digit i k h
  | succ f ih =>
    intro i k
    by_cases hi : -2 ^ 6 ≤ i ∧ i < 2 ^ 6
    · rw [Statements.encodeSAux, if_pos hi]
      exact single_digit i k
    · rw [Statements.encodeSAux, if_neg hi]
      intro h
      cases k with
      | zero =>
        have hp := encodeSAux_length_pos f (i / 2 ^ 7)
        rw [if_pos (by rw [List.length_cons]; omega), Nat.mul_zero, Int.pow_zero, Int.ediv_one]
        rfl
      | succ k =>
        have hk : k < (Statements.encodeSAux f (i / 2 ^ 7)).length := Nat.lt_of_succ_lt_succ h
        have hd : i / 2 ^ (7 * (k + 1)) = i / 2 ^ 7 / 2 ^ (7 * k) := by
          rw [Int.ediv_ediv_of_nonneg (by decide), ← Int.pow_add, Nat.mul_add, Nat.mul_one, Nat.add_comm 7]
        rw [List.getElem?_cons_succ, ih (i / 2 ^ 7) k hk, hd, List.length_cons]
        simp only [Nat.add_lt_add_iff_right]

theorem _root_.Statements.encode_s_digit.solution : type_of% @Statements.encode_s_digit := by
  intro i k h
  exact encodeSAux_digit i.natAbs i k h
