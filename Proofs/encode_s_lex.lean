import Statements

/-- Two lists of one length, each with one element more at its end, in lexicographic order. -/
theorem esl_snoc_lt (x y : Nat) : ∀ l m : List Nat, l.length = m.length →
    (l ++ [x] < m ++ [y] ↔ l < m ∨ (l = m ∧ x < y)) := by
  intro l
  induction l with
  | nil =>
    intro m h
    cases m with
    | nil => simp [List.cons_lt_cons_iff]
    | cons b m => simp at h
  | cons a l ih =>
    intro m h
    cases m with
    | nil => simp at h
    | cons b m =>
      have h' : l.length = m.length := by simpa using h
      have := ih m h'
      simp only [List.cons_append, List.cons_lt_cons_iff, this, List.cons.injEq]
      grind

theorem esl_small (f : Nat) (i : Int) (h : -64 ≤ i ∧ i < 64) :
    Statements.encodeSAux f i = [(i % 128).toNat] := by
  cases f with
  | zero => simp [Statements.encodeSAux]
  | succ f => simp [Statements.encodeSAux, h]

theorem esl_big (f : Nat) (i : Int) (h : ¬(-64 ≤ i ∧ i < 64)) :
    Statements.encodeSAux (f + 1) i = ((i % 128).toNat + 128) :: Statements.encodeSAux f (i / 128) := by
  simp [Statements.encodeSAux, h]

theorem esl_pos (f : Nat) (i : Int) : 0 < (Statements.encodeSAux f i).length := by
  cases f with
  | zero => simp [Statements.encodeSAux]
  | succ f =>
    by_cases h : -64 ≤ i ∧ i < 64
    · rw [esl_small _ _ h]; simp
    · rw [esl_big _ _ h]; simp

/-- The fuel does not matter once it suffices. -/
theorem esl_fuel : ∀ (f g : Nat) (i : Int), i.natAbs ≤ f → i.natAbs ≤ g →
    Statements.encodeSAux f i = Statements.encodeSAux g i := by
  intro f
  induction f with
  | zero =>
    intro g i hf hg
    have h : -64 ≤ i ∧ i < 64 := by omega
    rw [esl_small _ _ h, esl_small _ _ h]
  | succ f ih =>
    intro g i hf hg
    by_cases h : -64 ≤ i ∧ i < 64
    · rw [esl_small _ _ h, esl_small _ _ h]
    · cases g with
      | zero => omega
      | succ g => rw [esl_big _ _ h, esl_big _ _ h, ih g (i / 128) (by omega) (by omega)]

/-- The order, and that equal encodings come from equal values, for any fuel that suffices. -/
theorem esl_key : ∀ (f g : Nat) (i j : Int), i.natAbs ≤ f → j.natAbs ≤ g → (i < 0 ↔ j < 0) →
    (Statements.encodeSAux f i).length = (Statements.encodeSAux g j).length →
    (i < j ↔ (Statements.encodeSAux f i).reverse < (Statements.encodeSAux g j).reverse) ∧
    ((Statements.encodeSAux f i).reverse = (Statements.encodeSAux g j).reverse → i = j) := by
  intro f
  induction f with
  | zero =>
    intro g i j hi hj hs h
    have hi' : -64 ≤ i ∧ i < 64 := by omega
    by_cases hj' : -64 ≤ j ∧ j < 64
    · rw [esl_small _ _ hi', esl_small _ _ hj']
      simp only [List.reverse_singleton, List.cons_lt_cons_iff, List.cons.injEq, and_true,
        List.lt_irrefl, and_false, or_false]
      omega
    · cases g with
      | zero => omega
      | succ g =>
        have := esl_pos g (j / 128)
        rw [esl_small _ _ hi', esl_big _ _ hj'] at h
        simp only [List.length_cons, List.length_nil] at h
        omega
  | succ f ih =>
    intro g i j hi hj hs h
    by_cases hi' : -64 ≤ i ∧ i < 64
    · by_cases hj' : -64 ≤ j ∧ j < 64
      · rw [esl_small _ _ hi', esl_small _ _ hj']
        simp only [List.reverse_singleton, List.cons_lt_cons_iff, List.cons.injEq, and_true,
          List.lt_irrefl, and_false, or_false]
        omega
      · cases g with
        | zero => omega
        | succ g =>
          have := esl_pos g (j / 128)
          rw [esl_small _ _ hi', esl_big _ _ hj'] at h
          simp only [List.length_cons, List.length_nil] at h
          omega
    · by_cases hj' : -64 ≤ j ∧ j < 64
      · have := esl_pos f (i / 128)
        rw [esl_big _ _ hi', esl_small _ _ hj'] at h
        simp only [List.length_cons, List.length_nil] at h
        omega
      · cases g with
        | zero => omega
        | succ g =>
          rw [esl_big _ _ hi', esl_big _ _ hj'] at h
          simp only [List.length_cons] at h
          have hl : (Statements.encodeSAux f (i / 128)).length
              = (Statements.encodeSAux g (j / 128)).length := by omega
          have hk := ih g (i / 128) (j / 128) (by omega) (by omega) (by omega) hl
          have he : i / 128 = j / 128 → (Statements.encodeSAux f (i / 128)).reverse
              = (Statements.encodeSAux g (j / 128)).reverse := by
            intro e
            rw [← e, esl_fuel f g (i / 128) (by omega) (by omega)]
          rw [esl_big _ _ hi', esl_big _ _ hj', List.reverse_cons, List.reverse_cons,
            esl_snoc_lt _ _ _ _ (by simpa using hl)]
          constructor
          · rw [← hk.1]
            constructor
            · intro hlt
              by_cases e : i / 128 = j / 128
              · exact Or.inr ⟨he e, by omega⟩
              · exact Or.inl (by omega)
            · intro hor
              rcases hor with hlt | ⟨e, hlt⟩
              · omega
              · have := hk.2 e
                omega
          · intro e
            have e' := List.append_inj' e rfl
            have h1 := hk.2 e'.1
            have h2 := e'.2
            simp only [List.cons.injEq, and_true] at h2
            omega

theorem _root_.Statements.encode_s_lex.solution : type_of% @Statements.encode_s_lex := by
  intro i j hs h
  exact (esl_key i.natAbs j.natAbs i j (Nat.le_refl _) (Nat.le_refl _) hs h).1
