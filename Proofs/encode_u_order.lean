import Statements

/-- The encoder's loop gives the same bytes whatever its fuel, once the fuel reaches the value. -/
theorem encUOrder_fuel (f : Nat) : ∀ (g n : Nat), n ≤ f → n ≤ g →
    Statements.encodeUAux f n = Statements.encodeUAux g n := by
  induction f with
  | zero =>
    intro g n hf hg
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
      by_cases h : n < 2 ^ 7
      · simp only [Statements.encodeUAux, if_pos h]
      · simp only [Statements.encodeUAux, if_neg h]
        rw [ih g (n / 2 ^ 7) (by omega) (by omega)]

theorem encUOrder_small (n : Nat) (h : n < 2 ^ 7) : Statements.encodeU n = [n] := by
  unfold Statements.encodeU
  cases n with
  | zero => rfl
  | succ k => simp only [Statements.encodeUAux, if_pos h]

theorem encUOrder_big (n : Nat) (h : ¬ n < 2 ^ 7) :
    Statements.encodeU n = (n % 2 ^ 7 + 2 ^ 7) :: Statements.encodeU (n / 2 ^ 7) := by
  unfold Statements.encodeU
  cases n with
  | zero => omega
  | succ k =>
    simp only [Statements.encodeUAux, if_neg h]
    rw [encUOrder_fuel k ((k + 1) / 2 ^ 7) ((k + 1) / 2 ^ 7) (by omega) (by omega)]

theorem encUOrder_length_pos (n : Nat) : 0 < (Statements.encodeU n).length := by
  by_cases h : n < 2 ^ 7
  · rw [encUOrder_small n h]; simp
  · rw [encUOrder_big n h]; simp

/-- After one common list, the last element decides. -/
theorem encUOrder_last (l : List Nat) (x y : Nat) (h : x < y) : l ++ [x] < l ++ [y] := by
  induction l with
  | nil => exact List.cons_lt_cons_iff.2 (Or.inl h)
  | cons a l ih => exact List.cons_lt_cons_iff.2 (Or.inr ⟨rfl, ih⟩)

/-- Between lists of one length, an order already decided stays when an element is added at each end. -/
theorem encUOrder_append (l : List Nat) : ∀ (m : List Nat) (x y : Nat), l.length = m.length → l < m →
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

theorem encUOrder_forward (b : Nat) : ∀ a : Nat, a < b →
    (Statements.encodeU a).length < (Statements.encodeU b).length ∨
      ((Statements.encodeU a).length = (Statements.encodeU b).length ∧
        (Statements.encodeU a).reverse < (Statements.encodeU b).reverse) := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro a hab
    by_cases hb : b < 2 ^ 7
    · rw [encUOrder_small a (by omega), encUOrder_small b hb]
      exact Or.inr ⟨rfl, encUOrder_last [] a b hab⟩
    · by_cases ha : a < 2 ^ 7
      · left
        rw [encUOrder_small a ha, encUOrder_big b hb]
        have := encUOrder_length_pos (b / 2 ^ 7)
        simp only [List.length_cons, List.length_nil]
        omega
      · rw [encUOrder_big a ha, encUOrder_big b hb]
        simp only [List.length_cons, List.reverse_cons]
        by_cases hq : a / 2 ^ 7 = b / 2 ^ 7
        · right
          rw [hq]
          exact ⟨rfl, encUOrder_last _ _ _ (by omega)⟩
        · rcases ih (b / 2 ^ 7) (by omega) (a / 2 ^ 7) (by omega) with h | ⟨h, h'⟩
          · left; omega
          · right
            exact ⟨by omega, encUOrder_append _ _ _ _ (by simpa using h) h'⟩

theorem _root_.Statements.encode_u_order.solution : type_of% @Statements.encode_u_order := by
  intro a b
  constructor
  · exact encUOrder_forward b a
  · intro h
    rcases Nat.lt_trichotomy a b with hlt | heq | hgt
    · exact hlt
    · subst heq
      rcases h with h | ⟨_, h⟩
      · exact absurd h (Nat.lt_irrefl _)
      · exact absurd h (List.lt_irrefl _)
    · rcases h with h | ⟨h, h'⟩ <;> rcases encUOrder_forward a b hgt with k | ⟨k, k'⟩
      · omega
      · omega
      · omega
      · exact absurd k' (List.lt_asymm h')
