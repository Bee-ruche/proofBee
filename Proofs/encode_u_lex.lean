import Statements

theorem eul_fuel (f : Nat) : ∀ g n : Nat, n ≤ f → n ≤ g →
    Statements.encodeUAux f n = Statements.encodeUAux g n := by
  induction f with
  | zero =>
    intro g n hf _
    have h0 : n = 0 := by omega
    subst h0
    cases g with
    | zero => rfl
    | succ g => simp [Statements.encodeUAux]
  | succ f ih =>
    intro g n hf hg
    cases g with
    | zero =>
      have h0 : n = 0 := by omega
      subst h0
      simp [Statements.encodeUAux]
    | succ g =>
      by_cases hn : n < 2 ^ 7
      · simp only [Statements.encodeUAux, if_pos hn]
      · simp only [Statements.encodeUAux, if_neg hn]
        rw [ih g (n / 2 ^ 7) (by omega) (by omega)]

theorem eul_small (n : Nat) (h : n < 2 ^ 7) : Statements.encodeU n = [n] := by
  unfold Statements.encodeU
  cases n with
  | zero => rfl
  | succ n => simp only [Statements.encodeUAux, if_pos h]

theorem eul_big (n : Nat) (h : ¬ n < 2 ^ 7) :
    Statements.encodeU n = (n % 2 ^ 7 + 2 ^ 7) :: Statements.encodeU (n / 2 ^ 7) := by
  unfold Statements.encodeU
  cases n with
  | zero => omega
  | succ n =>
    simp only [Statements.encodeUAux, if_neg h]
    rw [eul_fuel n ((n + 1) / 2 ^ 7) ((n + 1) / 2 ^ 7) (by omega) (by omega)]

theorem eul_pos (n : Nat) : 0 < (Statements.encodeU n).length := by
  by_cases h : n < 2 ^ 7
  · rw [eul_small n h]; simp
  · rw [eul_big n h]; simp

/-- Lists of one length, each with one more element at its end. -/
theorem eul_snoc (x y : Nat) (l : List Nat) : ∀ m : List Nat, l.length = m.length →
    (l ++ [x] < m ++ [y] ↔ l < m ∨ (l = m ∧ x < y)) := by
  induction l with
  | nil =>
    intro m hm
    cases m with
    | nil => simp [List.cons_lt_cons_iff]
    | cons b m => simp at hm
  | cons a l ih =>
    intro m hm
    cases m with
    | nil => simp at hm
    | cons b m =>
      have hl : l.length = m.length := by simpa using hm
      simp only [List.cons_append, List.cons_lt_cons_iff, ih m hl, List.cons.injEq]
      grind

/-- The order, carried with the injectivity, by induction on a bound of `a`. -/
theorem eul_main (k : Nat) : ∀ a b : Nat, a ≤ k →
    (Statements.encodeU a).length = (Statements.encodeU b).length →
    (a < b ↔ (Statements.encodeU a).reverse < (Statements.encodeU b).reverse) ∧
      (Statements.encodeU a = Statements.encodeU b → a = b) := by
  induction k with
  | zero =>
    intro a b ha h
    have ha' : a < 2 ^ 7 := by omega
    by_cases hb : b < 2 ^ 7
    · rw [eul_small a ha', eul_small b hb]
      simp [List.cons_lt_cons_iff]
    · rw [eul_small a ha', eul_big b hb] at h
      have := eul_pos (b / 2 ^ 7)
      simp only [List.length_cons, List.length_nil] at h
      omega
  | succ k ih =>
    intro a b ha h
    by_cases ha' : a < 2 ^ 7
    · by_cases hb : b < 2 ^ 7
      · rw [eul_small a ha', eul_small b hb]
        simp [List.cons_lt_cons_iff]
      · rw [eul_small a ha', eul_big b hb] at h
        have := eul_pos (b / 2 ^ 7)
        simp only [List.length_cons, List.length_nil] at h
        omega
    · by_cases hb : b < 2 ^ 7
      · rw [eul_big a ha', eul_small b hb] at h
        have := eul_pos (a / 2 ^ 7)
        simp only [List.length_cons, List.length_nil] at h
        omega
      · rw [eul_big a ha', eul_big b hb] at h
        simp only [List.length_cons] at h
        have hl : (Statements.encodeU (a / 2 ^ 7)).length = (Statements.encodeU (b / 2 ^ 7)).length := by
          omega
        have hr := ih (a / 2 ^ 7) (b / 2 ^ 7) (by omega) hl
        rw [eul_big a ha', eul_big b hb]
        constructor
        · rw [List.reverse_cons, List.reverse_cons, eul_snoc _ _ _ _ (by simpa using hl), ← hr.1,
            List.reverse_inj]
          constructor
          · intro hab
            by_cases hq : a / 2 ^ 7 < b / 2 ^ 7
            · exact Or.inl hq
            · have hq' : a / 2 ^ 7 = b / 2 ^ 7 := by omega
              exact Or.inr ⟨by rw [hq'], by omega⟩
          · intro hab
            cases hab with
            | inl hq => omega
            | inr hq =>
              have hq' := hr.2 hq.1
              have hm := hq.2
              omega
        · intro he
          rw [List.cons.injEq] at he
          have hq' := hr.2 he.2
          have hm := he.1
          omega

theorem _root_.Statements.encode_u_lex.solution : type_of% @Statements.encode_u_lex := by
  intro a b h
  exact (eul_main a a b (Nat.le_refl a) h).1
