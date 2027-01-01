import Statements

theorem bsValueDigitsStep (b last F : Nat) (i j P : Int) (hb1 : 2 ^ 7 ≤ b) (hb2 : b < 2 ^ 8)
    (hi : i = 2 ^ 7 * j + ((b : Int) - 2 ^ 7))
    (e : j = (F : Int) - (if last < 2 ^ 6 then 0 else P)) :
    i = ((b % 2 ^ 7 + 2 ^ 7 * F : Nat) : Int) - (if last < 2 ^ 6 then 0 else P * 2 ^ 7) := by
  by_cases hl : last < 2 ^ 6
  · rw [if_pos hl] at e
    rw [if_pos hl]
    omega
  · rw [if_neg hl] at e
    rw [if_neg hl]
    omega

theorem bsValueDigitsAux (init : List Nat) (last : Nat) : ∀ (N : Nat) (i : Int),
    Statements.Bs N (init ++ [last]) i →
    i = (((init ++ [last]).foldr (fun b acc => b % 2 ^ 7 + 2 ^ 7 * acc) 0 : Nat) : Int) -
      (if last < 2 ^ 6 then 0 else 2 ^ (7 * (init.length + 1))) := by
  induction init with
  | nil =>
    intro N i h
    simp only [List.nil_append, List.foldr_cons, List.foldr_nil, List.length_nil]
    cases h with
    | pos h1 h2 =>
      rw [if_pos h1]
      omega
    | neg h1 h2 h3 =>
      rw [if_neg (by omega)]
      omega
    | more h1 h2 h3 h4 => cases h4
  | cons b t ih =>
    intro N i h
    have key : ∀ (M : Nat) (bs : List Nat), bs = t ++ [last] → Statements.Bs M (b :: bs) i →
        ∃ j : Int, 2 ^ 7 ≤ b ∧ b < 2 ^ 8 ∧ Statements.Bs (M - 7) bs j ∧
          i = 2 ^ 7 * j + ((b : Int) - 2 ^ 7) := by
      intro M bs hbs hb
      cases hb with
      | pos h1 h2 => simp at hbs
      | neg h1 h2 h3 => simp at hbs
      | more h1 h2 h3 h4 => exact ⟨_, h2, h1, h4, rfl⟩
    obtain ⟨j, hb1, hb2, hj, hi⟩ := key N (t ++ [last]) rfl h
    have e := ih (N - 7) j hj
    have hp : (2 : Int) ^ (7 * ((b :: t).length + 1)) = 2 ^ (7 * (t.length + 1)) * 2 ^ 7 := by
      rw [← Int.pow_add]
      rfl
    rw [hp, List.cons_append, List.foldr_cons]
    exact bsValueDigitsStep b last _ i j _ hb1 hb2 hi e

theorem _root_.Statements.bs_value_digits.solution : type_of% @Statements.bs_value_digits := by
  intro N init last i h
  exact bsValueDigitsAux init last N i h
