import Statements

open Statements

/-- With enough fuel, the encoder's loop does not depend on its fuel. -/
theorem euld_fuel (f : Nat) : ∀ (g n : Nat), n ≤ f → n ≤ g → encodeUAux f n = encodeUAux g n := by
  induction f with
  | zero =>
    intro g n hf hg
    have h0 : n = 0 := by omega
    subst h0
    cases g with
    | zero => rfl
    | succ g => simp [encodeUAux]
  | succ f ih =>
    intro g n hf hg
    cases g with
    | zero =>
      have h0 : n = 0 := by omega
      subst h0
      simp [encodeUAux]
    | succ g =>
      by_cases h : n < 2 ^ 7
      · simp only [encodeUAux, if_pos h]
      · simp only [encodeUAux, if_neg h]
        rw [ih g (n / 2 ^ 7) (by omega) (by omega)]

/-- A value under `2 ^ 7` takes one byte. -/
theorem euld_small (n : Nat) (h : n < 2 ^ 7) : (encodeU n).length = 1 := by
  cases n with
  | zero => rfl
  | succ m => simp only [encodeU, encodeUAux, if_pos h, List.length_cons, List.length_nil]

/-- Any other value takes one byte more than its quotient by `2 ^ 7`. -/
theorem euld_big (n : Nat) (h : ¬ n < 2 ^ 7) :
    (encodeU n).length = (encodeU (n / 2 ^ 7)).length + 1 := by
  cases n with
  | zero => omega
  | succ m =>
    have e : encodeUAux m ((m + 1) / 2 ^ 7) = encodeUAux ((m + 1) / 2 ^ 7) ((m + 1) / 2 ^ 7) :=
      euld_fuel m _ _ (by omega) (Nat.le_refl _)
    simp only [encodeU]
    rw [← e]
    simp only [encodeUAux, if_neg h, List.length_cons]

theorem euld_pos (n : Nat) : 1 ≤ (encodeU n).length := by
  by_cases h : n < 2 ^ 7
  · rw [euld_small n h]; exact Nat.le_refl 1
  · rw [euld_big n h]; omega

theorem euld_main (k : Nat) : ∀ n : Nat,
    (encodeU (n / 2 ^ (7 * k))).length = max 1 ((encodeU n).length - k) := by
  induction k with
  | zero =>
    intro n
    have := euld_pos n
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.sub_zero]
    omega
  | succ k ih =>
    intro n
    have e : n / 2 ^ (7 * (k + 1)) = n / 2 ^ 7 / 2 ^ (7 * k) := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
      congr 2
      omega
    rw [e, ih (n / 2 ^ 7)]
    by_cases h : n < 2 ^ 7
    · have h0 : n / 2 ^ 7 = 0 := Nat.div_eq_of_lt h
      rw [h0, euld_small n h, euld_small 0 (by omega)]
      omega
    · rw [euld_big n h]
      omega

theorem _root_.Statements.encode_u_length_div.solution : type_of% @Statements.encode_u_length_div :=
  fun n k => euld_main k n
