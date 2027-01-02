import Statements

/-- The powers of two of the statement, read as casts of natural numbers. -/
theorem bi_encode_valid_cast (k : Nat) : ((2 ^ k : Nat) : Int) = 2 ^ k := by
  rw [Int.natCast_pow]
  rfl

/-- The short case: a value of seven signed bits is its own last byte. -/
theorem bi_encode_valid_short (N : Nat) (i : Int) (h₁ : -2 ^ (N - 1) ≤ i) (h₂ : i < 2 ^ (N - 1))
    (l : -2 ^ 6 ≤ i) (u : i < 2 ^ 6) : Statements.Bs N [(i % 2 ^ 7).toNat] i := by
  have c := bi_encode_valid_cast (N - 1)
  rcases Int.lt_or_le i 0 with h | h
  focus
    have b := @Statements.Bs.neg N (i % 2 ^ 7).toNat (by omega) (by omega) (by omega)
    have e : (((i % 2 ^ 7).toNat : Nat) : Int) - 2 ^ 7 = i := by omega
    rw [e] at b
    exact b
  focus
    have b := @Statements.Bs.pos N (i % 2 ^ 7).toNat (by omega) (by omega)
    have e : (((i % 2 ^ 7).toNat : Nat) : Int) = i := by omega
    rw [e] at b
    exact b

/-- The encoder's loop is valid as soon as its fuel bounds the value. -/
theorem bi_encode_valid_aux (fuel : Nat) : ∀ (N : Nat) (i : Int), i.natAbs ≤ fuel → 0 < N →
    -2 ^ (N - 1) ≤ i → i < 2 ^ (N - 1) → Statements.Bs N (Statements.encodeSAux fuel i) i := by
  induction fuel with
  | zero =>
    intro N i hf _ h₁ h₂
    unfold Statements.encodeSAux
    exact bi_encode_valid_short N i h₁ h₂ (by omega) (by omega)
  | succ fuel ih =>
    intro N i hf hN h₁ h₂
    unfold Statements.encodeSAux
    rcases Classical.em (-2 ^ 6 ≤ i ∧ i < 2 ^ 6) with h | h
    focus
      rw [if_pos h]
      exact bi_encode_valid_short N i h₁ h₂ h.left h.right
    focus
      rw [if_neg h]
      have c := bi_encode_valid_cast (N - 1)
      have c' := bi_encode_valid_cast (N - 7 - 1)
      have big : N > 7 := by
        rcases Nat.lt_or_ge 7 N with g | g
        focus
          exact g
        focus
          have p : 2 ^ (N - 1) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
          omega
      have p : 2 ^ (N - 1) = 2 ^ (N - 7 - 1) * 2 ^ 7 := by
        rw [← Nat.pow_add]
        exact congrArg (fun k => 2 ^ k) (by omega)
      have r := ih (N - 7) (i / 2 ^ 7) (by omega) (by omega) (by omega) (by omega)
      have b := @Statements.Bs.more N ((i % 2 ^ 7).toNat + 2 ^ 7) _ _ (by omega) (by omega) big r
      have e : 2 ^ 7 * (i / 2 ^ 7) + ((((i % 2 ^ 7).toNat + 2 ^ 7 : Nat) : Int) - 2 ^ 7) = i := by omega
      rw [e] at b
      exact b

/-- The signed encoder writes every `sN(N)`. -/
theorem bi_encode_valid_signed (N : Nat) (i : Int) (hN : 0 < N) (h₁ : -2 ^ (N - 1) ≤ i) (h₂ : i < 2 ^ (N - 1)) :
    Statements.Bs N (Statements.encodeS i) i :=
  bi_encode_valid_aux i.natAbs N i (Nat.le_refl _) hN h₁ h₂

/-- The signed representative of `n` is in range, and `invSigned` takes it back to `n`. -/
theorem _root_.Statements.bi_encode_valid.solution : type_of% @Statements.bi_encode_valid := by
  intro N n hN hn
  have hc := bi_encode_valid_cast (N - 1)
  have hd := bi_encode_valid_cast N
  have hs : 2 ^ N = 2 * 2 ^ (N - 1) := by
    rw [Nat.mul_comm, ← Nat.pow_succ]
    exact congrArg (fun k => 2 ^ k) (by omega)
  by_cases h : n < 2 ^ (N - 1)
  · rw [if_pos h]
    refine ⟨(n : Int), bi_encode_valid_signed N _ hN (by omega) (by omega), ?_⟩
    unfold Statements.invSigned
    rw [if_pos (by omega)]
    omega
  · rw [if_neg h]
    refine ⟨(n : Int) - 2 ^ N, bi_encode_valid_signed N _ hN (by omega) (by omega), ?_⟩
    unfold Statements.invSigned
    rw [if_neg (by omega)]
    omega
