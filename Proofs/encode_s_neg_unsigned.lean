import Statements

/-- Twice a negative value is at least -2^(7L), `L` the number of bytes the signed loop gives it (enough fuel). -/
theorem negU_bound (f : Nat) : ∀ i : Int, i < 0 → i.natAbs ≤ f →
    -(2 : Int) ^ (7 * (Statements.encodeSAux f i).length) ≤ 2 * i := by
  induction f with
  | zero =>
    intro i hi hf
    omega
  | succ f ih =>
    intro i hi hf
    by_cases h : -2 ^ 6 ≤ i ∧ i < 2 ^ 6
    · rw [Statements.encodeSAux, if_pos h]
      show -(2 : Int) ^ 7 ≤ 2 * i
      omega
    · rw [Statements.encodeSAux, if_neg h, List.length_cons, Nat.mul_add, Int.pow_add]
      have hb := ih (i / 2 ^ 7) (by omega) (by omega)
      generalize (2 : Int) ^ (7 * (Statements.encodeSAux f (i / 2 ^ 7)).length) = p at hb
      show -(p * 2 ^ 7) ≤ 2 * i
      omega

/-- The statement for both loops, each with enough fuel. -/
theorem negU_aux (f : Nat) : ∀ (g : Nat) (i : Int), i < 0 → i.natAbs ≤ f →
    (i + 2 ^ (7 * (Statements.encodeSAux f i).length)).toNat ≤ g →
    Statements.encodeSAux f i =
      Statements.encodeUAux g (i + 2 ^ (7 * (Statements.encodeSAux f i).length)).toNat := by
  induction f with
  | zero =>
    intro g i hi hf
    omega
  | succ f ih =>
    intro g i hi hf
    by_cases h : -2 ^ 6 ≤ i ∧ i < 2 ^ 6
    · rw [Statements.encodeSAux, if_pos h]
      show (i + 2 ^ 7).toNat ≤ g → [(i % 2 ^ 7).toNat] = Statements.encodeUAux g (i + 2 ^ 7).toNat
      intro hg
      have hm : (i % 2 ^ 7).toNat = (i + 2 ^ 7).toNat := by omega
      cases g with
      | zero => omega
      | succ g => rw [Statements.encodeUAux, if_pos (by omega), hm]
    · rw [Statements.encodeSAux, if_neg h, List.length_cons, Nat.mul_add, Int.pow_add]
      have hb := negU_bound f (i / 2 ^ 7) (by omega) (by omega)
      have hr := fun g => ih g (i / 2 ^ 7) (by omega) (by omega)
      generalize (2 : Int) ^ (7 * (Statements.encodeSAux f (i / 2 ^ 7)).length) = p at hb hr
      show (i + p * 2 ^ 7).toNat ≤ g → _ = Statements.encodeUAux g (i + p * 2 ^ 7).toNat
      intro hg
      have hm : (i % 2 ^ 7).toNat = (i + p * 2 ^ 7).toNat % 2 ^ 7 := by omega
      have hd : (i / 2 ^ 7 + p).toNat = (i + p * 2 ^ 7).toNat / 2 ^ 7 := by omega
      cases g with
      | zero => omega
      | succ g =>
        rw [Statements.encodeUAux, if_neg (by omega), hm, ← hd, ← hr g (by omega)]

theorem _root_.Statements.encode_s_neg_unsigned.solution : type_of% @Statements.encode_s_neg_unsigned := by
  intro i h
  exact negU_aux i.natAbs _ i h (Nat.le_refl _) (Nat.le_refl _)
