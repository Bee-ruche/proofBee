import Statements

/-- The encoder's loop gives the same bytes whatever its fuel, once the fuel reaches the value's absolute value. -/
theorem encSOrder_fuel (f : Nat) : ∀ (g : Nat) (i : Int), i.natAbs ≤ f → i.natAbs ≤ g →
    Statements.encodeSAux f i = Statements.encodeSAux g i := by
  induction f with
  | zero =>
    intro g i hf hg
    have hi : -2 ^ 6 ≤ i ∧ i < 2 ^ 6 := by omega
    cases g with
    | zero => rfl
    | succ g => simp only [Statements.encodeSAux, if_pos hi]
  | succ f ih =>
    intro g i hf hg
    by_cases hi : -2 ^ 6 ≤ i ∧ i < 2 ^ 6
    · cases g with
      | zero => simp only [Statements.encodeSAux, if_pos hi]
      | succ g => simp only [Statements.encodeSAux, if_pos hi]
    · cases g with
      | zero => omega
      | succ g =>
        simp only [Statements.encodeSAux, if_neg hi]
        rw [ih g (i / 2 ^ 7) (by omega) (by omega)]

theorem encSOrder_small (i : Int) (h : -2 ^ 6 ≤ i ∧ i < 2 ^ 6) :
    Statements.encodeS i = [(i % 2 ^ 7).toNat] := by
  unfold Statements.encodeS
  generalize i.natAbs = k
  cases k with
  | zero => rfl
  | succ k => simp only [Statements.encodeSAux, if_pos h]

theorem encSOrder_big (i : Int) (h : ¬ (-2 ^ 6 ≤ i ∧ i < 2 ^ 6)) :
    Statements.encodeS i = ((i % 2 ^ 7).toNat + 2 ^ 7) :: Statements.encodeS (i / 2 ^ 7) := by
  unfold Statements.encodeS
  generalize hk : i.natAbs = k
  cases k with
  | zero => omega
  | succ k =>
    simp only [Statements.encodeSAux, if_neg h]
    rw [encSOrder_fuel k (i / 2 ^ 7).natAbs (i / 2 ^ 7) (by omega) (Nat.le_refl _)]

theorem encSOrder_length_pos (i : Int) : 0 < (Statements.encodeS i).length := by
  by_cases h : -2 ^ 6 ≤ i ∧ i < 2 ^ 6
  · rw [encSOrder_small i h]; simp
  · rw [encSOrder_big i h]; simp

/-- After one common list, the last element decides. -/
theorem encSOrder_last (l : List Nat) (x y : Nat) (h : x < y) : l ++ [x] < l ++ [y] := by
  induction l with
  | nil => exact List.cons_lt_cons_iff.2 (Or.inl h)
  | cons a l ih => exact List.cons_lt_cons_iff.2 (Or.inr ⟨rfl, ih⟩)

/-- Between lists of one length, an order already decided stays when an element is added at each end. -/
theorem encSOrder_append (l : List Nat) : ∀ (m : List Nat) (x y : Nat), l.length = m.length → l < m →
    l ++ [x] < m ++ [y] := by
  induction l with
  | nil =>
    intro m x y hl h
    cases m with
    | nil => exact absurd h (List.lt_irrefl _)
    | cons b m => simp at hl
  | cons a l ih =>
    intro m x y hl h
    cases m with
    | nil => simp at hl
    | cons b m =>
      have hl' : l.length = m.length := by simpa using hl
      rcases List.cons_lt_cons_iff.1 h with h | ⟨h, h'⟩
      · exact List.cons_lt_cons_iff.2 (Or.inl h)
      · exact List.cons_lt_cons_iff.2 (Or.inr ⟨h, ih m x y hl' h'⟩)

/-- Of two values of one sign, the smaller has the shorter encoding (the longer, below 0), or as long a one that comes
first when read from its last byte. -/
theorem encSOrder_forward (f : Nat) : ∀ i j : Int, i.natAbs ≤ f → (i < 0 ↔ j < 0) → i < j →
    (0 ≤ i ∧ (Statements.encodeS i).length < (Statements.encodeS j).length) ∨
      (i < 0 ∧ (Statements.encodeS j).length < (Statements.encodeS i).length) ∨
      ((Statements.encodeS i).length = (Statements.encodeS j).length ∧
        (Statements.encodeS i).reverse < (Statements.encodeS j).reverse) := by
  induction f using Nat.strongRecOn with
  | ind f ih =>
    intro i j hf hs hij
    by_cases hi : -2 ^ 6 ≤ i ∧ i < 2 ^ 6
    · by_cases hj : -2 ^ 6 ≤ j ∧ j < 2 ^ 6
      · rw [encSOrder_small i hi, encSOrder_small j hj]
        exact Or.inr (Or.inr ⟨rfl, encSOrder_last [] _ _ (by omega)⟩)
      · left
        rw [encSOrder_small i hi, encSOrder_big j hj]
        have := encSOrder_length_pos (j / 2 ^ 7)
        simp only [List.length_cons, List.length_nil]
        omega
    · by_cases hj : -2 ^ 6 ≤ j ∧ j < 2 ^ 6
      · right; left
        rw [encSOrder_big i hi, encSOrder_small j hj]
        have := encSOrder_length_pos (i / 2 ^ 7)
        simp only [List.length_cons, List.length_nil]
        omega
      · rw [encSOrder_big i hi, encSOrder_big j hj]
        simp only [List.length_cons, List.reverse_cons]
        by_cases hq : i / 2 ^ 7 = j / 2 ^ 7
        · right; right
          rw [hq]
          exact ⟨rfl, encSOrder_last _ _ _ (by omega)⟩
        · rcases ih (i / 2 ^ 7).natAbs (by omega) (i / 2 ^ 7) (j / 2 ^ 7) (Nat.le_refl _) (by omega) (by omega)
            with h | h | ⟨h, h'⟩
          · left; omega
          · right; left; omega
          · right; right
            exact ⟨by omega, encSOrder_append _ _ _ _ (by simpa using h) h'⟩

theorem _root_.Statements.encode_s_order.solution : type_of% @Statements.encode_s_order := by
  intro i j hs
  constructor
  · intro hij
    rcases encSOrder_forward i.natAbs i j (Nat.le_refl _) hs hij with ⟨h0, h⟩ | ⟨h0, h⟩ | h
    · left
      rw [if_neg (by omega)]
      exact h
    · left
      rw [if_pos h0]
      exact h
    · exact Or.inr h
  · intro h
    rcases Int.lt_trichotomy i j with hlt | heq | hgt
    · exact hlt
    · subst heq
      rcases h with h | ⟨_, h⟩
      · split at h <;> exact absurd h (Nat.lt_irrefl _)
      · exact absurd h (List.lt_irrefl _)
    · have k := encSOrder_forward j.natAbs j i (Nat.le_refl _) hs.symm hgt
      rcases h with h | ⟨h, h'⟩
      · split at h <;> omega
      · rcases k with k | k | ⟨_, k'⟩
        · omega
        · omega
        · exact absurd k' (List.lt_asymm h')
