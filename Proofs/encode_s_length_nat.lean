import Statements

/-- The signed loop ends at once on 0, whatever its fuel. -/
theorem sAux_zero_length (g : Nat) : (Statements.encodeSAux g 0).length = 1 := by
  cases g with
  | zero => rfl
  | succ g => rfl

/-- Both loops run on the same natural number, each with enough fuel: they drop the same seven bits at each step, and
the signed one stops at the same byte, or one later when the last seven bits are 2^6 or more. -/
theorem aux_length_nat (f : Nat) : ∀ n g : Nat, n ≤ f → n ≤ g →
    (Statements.encodeUAux f n).length ≤ (Statements.encodeSAux g (n : Int)).length ∧
    (Statements.encodeSAux g (n : Int)).length ≤ (Statements.encodeUAux f n).length + 1 := by
  induction f with
  | zero =>
    intro n g hf _
    have h0 : n = 0 := by omega
    subst h0
    have h := sAux_zero_length g
    have hu : (Statements.encodeUAux 0 0).length = 1 := rfl
    have hc : ((0 : Nat) : Int) = 0 := rfl
    rw [hc, h, hu]
    omega
  | succ f ih =>
    intro n g hf hg
    cases g with
    | zero =>
      have h0 : n = 0 := by omega
      subst h0
      exact ⟨Nat.le_refl 1, Nat.le_succ 1⟩
    | succ g =>
      have hdiv : (n : Int) / 2 ^ 7 = ((n / 2 ^ 7 : Nat) : Int) := by omega
      unfold Statements.encodeUAux Statements.encodeSAux
      by_cases h6 : n < 2 ^ 6
      · have hs : -2 ^ 6 ≤ (n : Int) ∧ (n : Int) < 2 ^ 6 := by omega
        have hu : n < 2 ^ 7 := by omega
        rw [if_pos hs, if_pos hu]
        exact ⟨Nat.le_refl 1, Nat.le_succ 1⟩
      · have hs : ¬ (-2 ^ 6 ≤ (n : Int) ∧ (n : Int) < 2 ^ 6) := by omega
        rw [if_neg hs, hdiv]
        by_cases h7 : n < 2 ^ 7
        · have hz : n / 2 ^ 7 = 0 := by omega
          have h := sAux_zero_length g
          have hc : ((0 : Nat) : Int) = 0 := rfl
          rw [if_pos h7, hz, hc]
          simp only [List.length_cons, List.length_nil, h]
          omega
        · have h := ih (n / 2 ^ 7) g (by omega) (by omega)
          rw [if_neg h7]
          simp only [List.length_cons]
          omega

theorem _root_.Statements.encode_s_length_nat.solution : type_of% @Statements.encode_s_length_nat := by
  intro n
  exact aux_length_nat n n (n : Int).natAbs (Nat.le_refl n) (by omega)
