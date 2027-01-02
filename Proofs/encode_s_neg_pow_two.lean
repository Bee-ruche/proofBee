import Statements

/-- A value of seven bits is one byte, whatever the fuel. -/
theorem encodeSAux_small (fuel : Nat) (i : Int) (h₁ : -2 ^ 6 ≤ i) (h₂ : i < 2 ^ 6) :
    Statements.encodeSAux fuel i = [(i % 2 ^ 7).toNat] := by
  cases fuel with
  | zero => rfl
  | succ f =>
    unfold Statements.encodeSAux
    exact if_pos (And.intro h₁ h₂)

/-- Each factor `2 ^ 7` of a negative value is one byte 0x80, as long as there is fuel. -/
theorem encodeSAux_neg_pow (r : Nat) (hr : r < 7) (q : Nat) : ∀ fuel : Nat, q ≤ fuel →
    Statements.encodeSAux fuel (-((2 ^ (7 * q + r) : Nat) : Int)) =
      List.replicate q 0x80 ++ [2 ^ 7 - 2 ^ r] := by
  induction q with
  | zero =>
    intro fuel _
    have h : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
    rcases h with h | h | h | h | h | h | h <;> subst h <;>
      exact encodeSAux_small fuel _ (by decide) (by decide)
  | succ q ih =>
    intro fuel hf
    cases fuel with
    | zero => omega
    | succ f =>
      have hp : 2 ^ (7 * (q + 1) + r) = 2 ^ (7 * q + r) * 128 := by
        rw [show 7 * (q + 1) + r = 7 * q + r + 7 by omega, Nat.pow_add]
      have hpos : 0 < 2 ^ (7 * q + r) := Nat.pow_pos (by decide)
      have ih' := ih f (by omega)
      rw [hp]
      generalize 2 ^ (7 * q + r) = m at hpos ih'
      unfold Statements.encodeSAux
      rw [if_neg (by omega), show (-((m * 128 : Nat) : Int)) / 2 ^ 7 = -(m : Int) by omega,
        show (-((m * 128 : Nat) : Int)) % 2 ^ 7 = 0 by omega, ih']
      rfl

theorem _root_.Statements.encode_s_neg_pow_two.solution : type_of% @Statements.encode_s_neg_pow_two := by
  intro k
  have hk : 7 * (k / 7) + k % 7 = k := Nat.div_add_mod k 7
  have hlt : k < 2 ^ k := Nat.lt_two_pow_self
  have hv : (-2 ^ k : Int) = -((2 ^ k : Nat) : Int) := by
    rw [Int.natCast_pow]
    rfl
  have h := encodeSAux_neg_pow (k % 7) (Nat.mod_lt k (by decide)) (k / 7) (2 ^ k) (by omega)
  rw [hk] at h
  unfold Statements.encodeS
  rw [hv, Int.natAbs_neg, Int.natAbs_natCast]
  exact h
