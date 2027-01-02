import Statements

/-- A bitwise « or » of two numbers, split at the seventh bit. -/
theorem bu_or_split (a b d e : Nat) (hd : d < 2 ^ 7) (he : e < 2 ^ 7) :
    (2 ^ 7 * a + d) ||| (2 ^ 7 * b + e) = 2 ^ 7 * (a ||| b) + (d ||| e) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_two_pow_mul_add a hd, Nat.testBit_two_pow_mul_add b he,
    Nat.testBit_two_pow_mul_add (a ||| b) (Nat.or_lt_two_pow hd he)]
  by_cases h : i < 7
  · simp only [h, if_true, Nat.testBit_or]
  · simp only [h, if_false, Nat.testBit_or]

/-- The bytes that go on: the continuation bit stays, and the low seven bits are combined. -/
theorem bu_or_byte (n k : Nat) (hn : n < 2 ^ 8) (hn' : n ≥ 2 ^ 7) (hk : k < 2 ^ 8) (hk' : k ≥ 2 ^ 7) :
    n ||| k = 2 ^ 7 + ((n - 2 ^ 7) ||| (k - 2 ^ 7)) := by
  have h := bu_or_split 1 1 (n - 2 ^ 7) (k - 2 ^ 7) (by omega) (by omega)
  have e₁ : 2 ^ 7 * 1 + (n - 2 ^ 7) = n := by omega
  have e₂ : 2 ^ 7 * 1 + (k - 2 ^ 7) = k := by omega
  have e₃ : (1 ||| 1 : Nat) = 1 := by decide
  rw [e₁, e₂, e₃] at h
  omega

theorem bu_or_ne_nil {N a : Nat} {bs : List Nat} (h : Statements.Bu N bs a) : bs.length ≠ 0 := by
  cases h <;> simp

theorem bu_or_main {N a : Nat} {bs : List Nat} (h₁ : Statements.Bu N bs a) :
    ∀ (cs : List Nat) (b : Nat), Statements.Bu N cs b → bs.length = cs.length →
      Statements.Bu N (List.zipWith (fun x y => x ||| y) bs cs) (a ||| b) := by
  induction h₁ with
  | last hn hN =>
    intro cs b h₂ hl
    cases h₂ with
    | last hk hK => exact Statements.Bu.last (Nat.or_lt_two_pow hn hk) (Nat.or_lt_two_pow hN hK)
    | more _ _ _ h =>
      have := bu_or_ne_nil h
      simp only [List.length_cons, List.length_nil] at hl
      omega
  | @more N n m bs hn hn' hN h ih =>
    intro cs b h₂ hl
    cases h₂ with
    | last _ _ =>
      have := bu_or_ne_nil h
      simp only [List.length_cons, List.length_nil] at hl
      omega
    | @more _ k m' cs hk hk' _ h' =>
      have hb := bu_or_byte n k hn hn' hk hk'
      have e : (n ||| k) - 2 ^ 7 = (n - 2 ^ 7) ||| (k - 2 ^ 7) := by omega
      rw [bu_or_split m m' (n - 2 ^ 7) (k - 2 ^ 7) (by omega) (by omega), ← e]
      have hg : n ||| k ≥ 2 ^ 7 := by omega
      exact Statements.Bu.more (Nat.or_lt_two_pow hn hk) hg hN
        (ih cs m' h' (by simpa using hl))

theorem _root_.Statements.bu_or.solution : type_of% @Statements.bu_or := by
  intro N bs cs a b h₁ h₂ hl
  exact bu_or_main h₁ cs b h₂ hl
