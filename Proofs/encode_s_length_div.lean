import Statements

open Statements

/-- The signed encoder's loop does not depend on its fuel, once there is enough of it. -/
theorem encodeSAux_fuel_div (f : Nat) : ∀ (g : Nat) (i : Int), i.natAbs ≤ f → i.natAbs ≤ g →
    encodeSAux f i = encodeSAux g i := by
  induction f with
  | zero =>
    intro g i hf _
    have h0 : i = 0 := by omega
    subst h0
    cases g with
    | zero => rfl
    | succ g => simp [encodeSAux]
  | succ f ih =>
    intro g i hf hg
    cases g with
    | zero =>
      have h0 : i = 0 := by omega
      subst h0
      simp [encodeSAux]
    | succ g =>
      by_cases h : -2 ^ 6 ≤ i ∧ i < 2 ^ 6
      · rw [encodeSAux, encodeSAux, if_pos h, if_pos h]
      · rw [encodeSAux, encodeSAux, if_neg h, if_neg h, ih g (i / 2 ^ 7) (by omega) (by omega)]

/-- A value that fits seven bits takes one byte. -/
theorem encodeS_length_small_div (i : Int) (h : -2 ^ 6 ≤ i ∧ i < 2 ^ 6) : (encodeS i).length = 1 := by
  unfold encodeS
  cases i.natAbs with
  | zero => rfl
  | succ f => rw [encodeSAux, if_pos h]; rfl

/-- Any other value takes one byte more than its quotient by `2 ^ 7`. -/
theorem encodeS_length_large_div (i : Int) (h : ¬(-2 ^ 6 ≤ i ∧ i < 2 ^ 6)) :
    (encodeS i).length = (encodeS (i / 2 ^ 7)).length + 1 := by
  unfold encodeS
  cases hf : i.natAbs with
  | zero => omega
  | succ f =>
    rw [encodeSAux, if_neg h, List.length_cons,
      encodeSAux_fuel_div f (i / 2 ^ 7).natAbs (i / 2 ^ 7) (by omega) (Nat.le_refl _)]

/-- An encoding holds one byte at least. -/
theorem encodeS_length_pos_div (i : Int) : 1 ≤ (encodeS i).length := by
  by_cases h : -2 ^ 6 ≤ i ∧ i < 2 ^ 6
  · rw [encodeS_length_small_div i h]; exact Nat.le_refl 1
  · rw [encodeS_length_large_div i h]; omega

/-- The case `k = 1`: seven low bits dropped, one byte less, and one at least. -/
theorem encodeS_length_step_div (i : Int) :
    (encodeS (i / 2 ^ 7)).length = max 1 ((encodeS i).length - 1) := by
  by_cases h : -2 ^ 6 ≤ i ∧ i < 2 ^ 6
  · rw [encodeS_length_small_div i h, encodeS_length_small_div (i / 2 ^ 7) (by omega)]; rfl
  · have h1 := encodeS_length_large_div i h
    have h2 := encodeS_length_pos_div (i / 2 ^ 7)
    omega

theorem _root_.Statements.encode_s_length_div.solution : type_of% @Statements.encode_s_length_div := by
  intro i k
  induction k with
  | zero =>
    have h := encodeS_length_pos_div i
    rw [Nat.mul_zero, Int.pow_zero, Int.ediv_one]
    omega
  | succ k ih =>
    have hq : i / 2 ^ (7 * (k + 1)) = i / 2 ^ (7 * k) / 2 ^ 7 := by
      rw [Nat.mul_succ, Int.pow_add, Int.ediv_ediv_of_nonneg (Int.le_of_lt (Int.pow_pos (by decide)))]
    rw [hq, encodeS_length_step_div, ih]
    omega
