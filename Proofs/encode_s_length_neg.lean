import Statements

/-- A value in the range of one byte takes one byte, whatever the fuel. -/
theorem neg_len_one (g : Nat) (j : Int) (h₁ : -64 ≤ j) (h₂ : j < 64) :
    (Statements.encodeSAux g j).length = 1 := by
  cases g with
  | zero => rfl
  | succ g =>
    have h : -2 ^ 6 ≤ j ∧ j < 2 ^ 6 := by omega
    rw [Statements.encodeSAux, if_pos h]
    rfl

/-- A value out of that range takes one byte more than its quotient by 2^7. -/
theorem neg_len_succ (g : Nat) (j : Int) (h : ¬ (-64 ≤ j ∧ j < 64)) :
    (Statements.encodeSAux (g + 1) j).length = (Statements.encodeSAux g (j / 128)).length + 1 := by
  have h' : ¬ (-2 ^ 6 ≤ j ∧ j < 2 ^ 6) := by omega
  rw [Statements.encodeSAux, if_neg h']
  rfl

/-- The bound for the opposite `-i` and the complement `-i - 1` together: the quotients by 2^7 stay in one of the two
cases. Only the fuel of `i` has to be enough. -/
theorem neg_len_aux (f : Nat) : ∀ (g : Nat) (i j : Int), i.natAbs ≤ f → (j = -i ∨ j = -i - 1) →
    (Statements.encodeSAux g j).length ≤ (Statements.encodeSAux f i).length + 1 := by
  induction f with
  | zero =>
    intro g i j hf hj
    rw [neg_len_one g j (by omega) (by omega)]
    omega
  | succ f ih =>
    intro g i j hf hj
    cases g with
    | zero =>
      have h : (Statements.encodeSAux 0 j).length = 1 := rfl
      omega
    | succ g =>
      rcases Classical.em (-64 ≤ j ∧ j < 64) with hr | hr
      focus
        rw [neg_len_one (g + 1) j hr.left hr.right]
        omega
      rw [neg_len_succ g j hr]
      rcases Classical.em (-64 ≤ i ∧ i < 64) with hi | hi
      focus
        rw [neg_len_one g (j / 128) (by omega) (by omega), neg_len_one (f + 1) i hi.left hi.right]
        omega
      rw [neg_len_succ f i hi]
      exact Nat.succ_le_succ (ih g (i / 128) (j / 128) (by omega) (by omega))

theorem _root_.Statements.encode_s_length_neg.solution : type_of% @Statements.encode_s_length_neg := by
  intro i
  exact neg_len_aux i.natAbs (-i).natAbs i (-i) (Nat.le_refl _) (Or.inl rfl)
