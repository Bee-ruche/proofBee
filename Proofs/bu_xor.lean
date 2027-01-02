import Statements

open Statements

/-- An exclusive or of two numbers written as a high part and seven low bits is done part by part. -/
theorem bu_xor_split (a b d e : Nat) (hd : d < 2 ^ 7) (he : e < 2 ^ 7) :
    (2 ^ 7 * a + d) ^^^ (2 ^ 7 * b + e) = 2 ^ 7 * (a ^^^ b) + (d ^^^ e) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow_mul_add a hd, Nat.testBit_two_pow_mul_add b he,
    Nat.testBit_two_pow_mul_add (a ^^^ b) (Nat.xor_lt_two_pow hd he)]
  by_cases h : j < 7
  · simp only [h, if_true, Nat.testBit_xor]
  · simp only [h, if_false, Nat.testBit_xor]

/-- The byte that goes on: its continuation bit comes from the second byte alone. -/
theorem bu_xor_byte (x y : Nat) (hx : x < 2 ^ 8) (hx' : x ≥ 2 ^ 7) (hy : y < 2 ^ 8) (hy' : y ≥ 2 ^ 7) :
    x % 2 ^ 7 ^^^ y = 2 ^ 7 + ((x - 2 ^ 7) ^^^ (y - 2 ^ 7)) := by
  have h := bu_xor_split 0 1 (x - 2 ^ 7) (y - 2 ^ 7) (by omega) (by omega)
  have e1 : x % 2 ^ 7 = 2 ^ 7 * 0 + (x - 2 ^ 7) := by omega
  have e2 : 2 ^ 7 * 1 + (y - 2 ^ 7) = y := by omega
  have e3 : (0 : Nat) ^^^ 1 = 1 := by decide
  rw [e2, e3, ← e1, Nat.mul_one] at h
  exact h

theorem _root_.Statements.bu_xor.solution : type_of% @Statements.bu_xor := by
  intro N bs cs a b h₁ h₂ hl
  induction h₁ generalizing cs b with
  | @last N n hn hN =>
    cases h₂ with
    | @last _ _ hm hM =>
      show Bu N [n % 2 ^ 7 ^^^ b] (n ^^^ b)
      rw [Nat.mod_eq_of_lt hn]
      exact Bu.last (Nat.xor_lt_two_pow hn hm) (Nat.xor_lt_two_pow hN hM)
    | more _ _ _ h =>
      cases h <;> simp at hl
  | @more N n m bs hn hn' hN h ih =>
    cases h₂ with
    | last _ _ => cases h <;> simp at hl
    | @more _ k l ds hk hk' _ h' =>
      have hr := ih ds l h' (by simpa using hl)
      have hlt : (n - 2 ^ 7) ^^^ (k - 2 ^ 7) < 2 ^ 7 := Nat.xor_lt_two_pow (by omega) (by omega)
      have hb := bu_xor_byte n k hn hn' hk hk'
      rw [bu_xor_split m l _ _ (by omega) (by omega)]
      show Bu N ((n % 2 ^ 7 ^^^ k) :: List.zipWith (fun x y => x % 2 ^ 7 ^^^ y) bs ds) _
      have e : (n - 2 ^ 7) ^^^ (k - 2 ^ 7) = (n % 2 ^ 7 ^^^ k) - 2 ^ 7 := by omega
      rw [e]
      exact Bu.more (by omega) (by omega) hN hr
