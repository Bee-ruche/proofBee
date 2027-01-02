import Statements

open Statements

/-- Any fuel of at least `i.natAbs` gives the same bytes. -/
theorem encSucc_fuel (f : Nat) : ∀ (g : Nat) (i : Int), i.natAbs ≤ f → i.natAbs ≤ g →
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

/-- The values of one byte. -/
theorem encSucc_small (i : Int) (hs : -2 ^ 6 ≤ i ∧ i < 2 ^ 6) : encodeS i = [(i % 2 ^ 7).toNat] := by
  rw [encodeS, encSucc_fuel i.natAbs (i.natAbs + 1) i (by omega) (by omega), encodeSAux, if_pos hs]

/-- The other values: a continuation byte, then the rest. -/
theorem encSucc_large (i : Int) (hs : ¬(-2 ^ 6 ≤ i ∧ i < 2 ^ 6)) :
    encodeS i = ((i % 2 ^ 7).toNat + 2 ^ 7) :: encodeS (i / 2 ^ 7) := by
  rw [encodeS, encSucc_fuel i.natAbs (i.natAbs + 1) i (by omega) (by omega), encodeSAux, if_neg hs,
    encodeS, encSucc_fuel i.natAbs (i / 2 ^ 7).natAbs (i / 2 ^ 7) (by omega) (by omega)]

theorem _root_.Statements.encode_s_succ.solution : type_of% @Statements.encode_s_succ := by
  intro i h h₁ h₂
  by_cases hs : -2 ^ 6 ≤ i ∧ i < 2 ^ 6
  · refine ⟨(i % 2 ^ 7).toNat, [], encSucc_small i hs, ?_⟩
    rw [encSucc_small (i + 1) (by omega)]
    have e : ((i + 1) % 2 ^ 7).toNat = (i % 2 ^ 7).toNat + 1 := by omega
    rw [e]
  · refine ⟨(i % 2 ^ 7).toNat + 2 ^ 7, encodeS (i / 2 ^ 7), encSucc_large i hs, ?_⟩
    rw [encSucc_large (i + 1) (by omega)]
    have e : ((i + 1) % 2 ^ 7).toNat + 2 ^ 7 = (i % 2 ^ 7).toNat + 2 ^ 7 + 1 := by omega
    have q : (i + 1) / 2 ^ 7 = i / 2 ^ 7 := by omega
    rw [e, q]
