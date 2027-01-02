import Statements

/-- The value is `k` bytes 0xFF then 0x3F, whatever the fuel, once it is enough. -/
theorem esoAux (k : Nat) : ∀ (f : Nat), ((2 : Int) ^ (7 * k + 6) - 1).natAbs ≤ f →
    Statements.encodeSAux f (2 ^ (7 * k + 6) - 1) = List.replicate k 0xFF ++ [0x3F] := by
  induction k with
  | zero =>
    intro f _
    cases f with
    | zero => decide
    | succ f => rfl
  | succ k ih =>
    intro f hf
    have hp : (2 : Int) ^ (7 * (k + 1) + 6) = 2 ^ (7 * k + 6) * 2 ^ 7 := by
      rw [← Int.pow_add, show 7 * (k + 1) + 6 = 7 * k + 6 + 7 by omega]
    have hm : (0 : Int) < 2 ^ (7 * k + 6) := Int.pow_pos (by decide)
    rw [hp] at hf
    rw [hp]
    generalize hv : (2 : Int) ^ (7 * k + 6) = m at hf hm ih
    cases f with
    | zero => omega
    | succ f =>
      have hn : ¬ (-2 ^ 6 ≤ m * 2 ^ 7 - 1 ∧ m * 2 ^ 7 - 1 < 2 ^ 6) := by omega
      have hd : (m * 2 ^ 7 - 1) / 2 ^ 7 = m - 1 := by omega
      have hr : ((m * 2 ^ 7 - 1) % 2 ^ 7).toNat + 2 ^ 7 = 0xFF := by omega
      simp only [Statements.encodeSAux, if_neg hn]
      rw [hd, hr, ih f (by omega), List.replicate_succ, List.cons_append]

theorem _root_.Statements.encode_s_ones.solution : type_of% @Statements.encode_s_ones := by
  intro k
  exact esoAux k _ (Nat.le_refl _)
