import Statements

open Statements in
/-- Any fuel encodes 0 as the one byte 0x00. -/
theorem encodeSAux_zero_pow_two (fuel : Nat) : encodeSAux fuel 0 = [0x00] := by
  cases fuel <;> simp [encodeSAux]

open Statements in
/-- The encoder's loop on `2 ^ (7 * q + r)`, for any fuel above `q`. -/
theorem encodeSAux_pow_two (r : Nat) (hr : r < 7) (q : Nat) : ∀ fuel : Nat, q < fuel →
    encodeSAux fuel (2 ^ (7 * q + r)) =
      List.replicate q 0x80 ++ (if r = 6 then [0xC0, 0x00] else [2 ^ r]) := by
  induction q with
  | zero =>
    intro fuel hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have h : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [encodeSAux, encodeSAux_zero_pow_two]
  | succ q ih =>
    intro fuel hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hpow : (2 : Int) ^ (7 * (q + 1) + r) = 128 * 2 ^ (7 * q + r) := by
      rw [show 7 * (q + 1) + r = 7 + (7 * q + r) by omega, Int.pow_add]
      rfl
    have hpos : (0 : Int) < 2 ^ (7 * q + r) := Int.pow_pos (by decide)
    have hrec := ih f (by omega)
    rw [hpow]
    generalize (2 : Int) ^ (7 * q + r) = x at hpos hrec
    have hout : ¬ (-2 ^ 6 ≤ 128 * x ∧ 128 * x < 2 ^ 6) := by omega
    have hmod : (128 * x % 2 ^ 7).toNat + 2 ^ 7 = 0x80 := by omega
    have hdiv : 128 * x / 2 ^ 7 = x := by omega
    rw [encodeSAux, if_neg hout, hmod, hdiv, hrec, List.replicate_succ, List.cons_append]

theorem _root_.Statements.encode_s_pow_two.solution : type_of% @Statements.encode_s_pow_two := by
  intro k
  have habs : ((2 : Int) ^ k).natAbs = 2 ^ k := by
    rw [Int.natAbs_pow]
    rfl
  have hlt : k < 2 ^ k := Nat.lt_two_pow_self
  have h := encodeSAux_pow_two (k % 7) (by omega) (k / 7) (2 ^ k) (by omega)
  rw [Nat.div_add_mod] at h
  rw [Statements.encodeS, habs]
  exact h
