import Statements

/-- The « and » of two numbers cut at the bit 7 is taken part by part. -/
theorem bu_and_split (a b d e : Nat) (hd : d < 2 ^ 7) (he : e < 2 ^ 7) :
    (2 ^ 7 * a + d) &&& (2 ^ 7 * b + e) = 2 ^ 7 * (a &&& b) + (d &&& e) := by
  have hde : d &&& e < 2 ^ 7 := Nat.and_lt_two_pow d he
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add a hd, Nat.testBit_two_pow_mul_add b he,
    Nat.testBit_two_pow_mul_add (a &&& b) hde]
  by_cases h : i < 7
  · simp only [h, if_true, Nat.testBit_and]
  · simp only [h, if_false, Nat.testBit_and]

/-- The « and » of two bytes that go on is a byte that goes on, and its low part is the « and » of theirs. -/
theorem bu_and_byte (n k : Nat) (hn : n < 2 ^ 8) (hn' : n ≥ 2 ^ 7) (hk : k < 2 ^ 8) (hk' : k ≥ 2 ^ 7) :
    n &&& k = 2 ^ 7 + ((n - 2 ^ 7) &&& (k - 2 ^ 7)) := by
  have h := bu_and_split 1 1 (n - 2 ^ 7) (k - 2 ^ 7) (by omega) (by omega)
  have e₁ : 2 ^ 7 * 1 + (n - 2 ^ 7) = n := by omega
  have e₂ : 2 ^ 7 * 1 + (k - 2 ^ 7) = k := by omega
  have e₃ : (1 &&& 1 : Nat) = 1 := by decide
  rw [e₁, e₂, e₃] at h
  exact h

theorem _root_.Statements.bu_and.solution : type_of% @Statements.bu_and := by
  intro N bs cs a b h₁
  induction h₁ generalizing cs b with
  | last hn hN =>
    intro h₂ hl
    cases h₂ with
    | last hk hK => exact Statements.Bu.last (Nat.and_lt_two_pow _ hk) (Nat.and_lt_two_pow _ hK)
    | more hk hk' hK h =>
      cases h with
      | last _ _ => simp at hl
      | more _ _ _ _ => simp at hl
  | @more N n m bs hn hn' hN h ih =>
    intro h₂ hl
    cases h₂ with
    | last hk hK =>
      cases h with
      | last _ _ => simp at hl
      | more _ _ _ _ => simp at hl
    | @more _ k p cs hk hk' hK h' =>
      have hl' : bs.length = cs.length := by
        simp only [List.length_cons] at hl
        omega
      have hb := bu_and_byte n k hn hn' hk hk'
      have hlow : (n - 2 ^ 7) &&& (k - 2 ^ 7) < 2 ^ 7 := Nat.and_lt_two_pow _ (by omega)
      have hv : (2 ^ 7 * m + (n - 2 ^ 7)) &&& (2 ^ 7 * p + (k - 2 ^ 7))
          = 2 ^ 7 * (m &&& p) + ((n &&& k) - 2 ^ 7) := by
        rw [bu_and_split m p _ _ (by omega) (by omega), hb]
        omega
      rw [hv]
      have hlt : n &&& k < 2 ^ 8 := by omega
      have hge : n &&& k ≥ 2 ^ 7 := by omega
      exact Statements.Bu.more hlt hge hN (ih cs p h' hl')
