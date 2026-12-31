import Statements

theorem bs_unique_aux {N : Nat} {bs : List Nat} {i : Int} (h : Statements.Bs N bs i) :
    ∀ j : Int, Statements.Bs N bs j → i = j := by
  induction h with
  | pos h1 h2 =>
    intro j hj
    cases hj <;> first | rfl | omega
  | neg h1 h2 h3 =>
    intro j hj
    cases hj <;> first | rfl | omega
  | more h1 h2 h3 h4 ih =>
    intro j hj
    cases hj with
    | pos g1 g2 => omega
    | neg g1 g2 g3 => omega
    | more g1 g2 g3 g4 =>
      have e := ih _ g4
      rw [e]

theorem _root_.Statements.bi_unique.solution : type_of% @Statements.bi_unique := by
  intro N bs n m h₁ h₂
  obtain ⟨i, hi, hn⟩ := h₁
  obtain ⟨j, hj, hm⟩ := h₂
  have e : i = j := bs_unique_aux hi j hj
  rw [hn, hm, e]
