import Statements

open Statements

/-- Any fuel of at least `i.natAbs` gives the same bytes. -/
theorem encSuccCarry_fuel (f : Nat) : ∀ (g : Nat) (i : Int), i.natAbs ≤ f → i.natAbs ≤ g →
    encodeSAux f i = encodeSAux g i := by
  induction f with
  | zero =>
    intro g i hf hg
    have hi : i = 0 := by omega
    subst hi
    cases g with
    | zero => rfl
    | succ g => simp [encodeSAux]
  | succ f ih =>
    intro g i hf hg
    cases g with
    | zero =>
      have hi : i = 0 := by omega
      subst hi
      simp [encodeSAux]
    | succ g =>
      by_cases hs : -2 ^ 6 ≤ i ∧ i < 2 ^ 6
      · rw [encodeSAux, encodeSAux, if_pos hs, if_pos hs]
      · rw [encodeSAux, encodeSAux, if_neg hs, if_neg hs, ih g (i / 2 ^ 7) (by omega) (by omega)]

/-- A value of more than one byte: a continuation byte, then the rest. -/
theorem encSuccCarry_large (i : Int) (hs : ¬(-2 ^ 6 ≤ i ∧ i < 2 ^ 6)) :
    encodeS i = ((i % 2 ^ 7).toNat + 2 ^ 7) :: encodeS (i / 2 ^ 7) := by
  rw [encodeS, encSuccCarry_fuel i.natAbs (i.natAbs + 1) i (by omega) (by omega), encodeSAux, if_neg hs,
    encodeS, encSuccCarry_fuel i.natAbs (i / 2 ^ 7).natAbs (i / 2 ^ 7) (by omega) (by omega)]

theorem _root_.Statements.encode_s_succ_carry.solution : type_of% @Statements.encode_s_succ_carry := by
  intro i h h₁
  rw [encSuccCarry_large (i + 1) (by omega)]
  have e : ((i + 1) % 2 ^ 7).toNat + 2 ^ 7 = 0x80 := by omega
  have q : (i + 1) / 2 ^ 7 = i / 2 ^ 7 + 1 := by omega
  rw [e, q]
