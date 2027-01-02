import Statements

theorem bs_value_of_bu_length_pos {M : Nat} {bs : List Nat} {i : Int} (h : Statements.Bs M bs i) :
    0 < bs.length := by
  cases h <;> simp

theorem bs_value_of_bu_step (n m A : Nat) (j P : Int) (h8 : n < 2 ^ 8) (h7 : n ≥ 2 ^ 7)
    (hj : j = if m < A then (m : Int) else (m : Int) - P) :
    2 ^ 7 * j + ((n : Int) - 2 ^ 7) =
      if 2 ^ 7 * m + (n - 2 ^ 7) < 2 ^ 7 * A then ((2 ^ 7 * m + (n - 2 ^ 7) : Nat) : Int)
      else ((2 ^ 7 * m + (n - 2 ^ 7) : Nat) : Int) - 2 ^ 7 * P := by
  split at hj <;> split <;> omega

theorem bs_value_of_bu_aux {N : Nat} {bs : List Nat} {n : Nat} (h₁ : Statements.Bu N bs n) :
    ∀ (M : Nat) (i : Int), Statements.Bs M bs i →
      i = if n < 2 ^ (7 * bs.length - 1) then (n : Int) else (n : Int) - 2 ^ (7 * bs.length) := by
  induction h₁ with
  | @last N n h7 hN =>
    intro M i h₂
    have e1 : 2 ^ (7 * [n].length - 1) = 64 := rfl
    have e2 : (2 : Int) ^ (7 * [n].length) = 128 := rfl
    rw [e1, e2]
    cases h₂ with
    | pos h _ => split <;> omega
    | neg h _ _ => split <;> omega
    | more _ h _ _ => omega
  | @more N n m bs h8 h7 hN hb ih =>
    intro M i h₂
    cases h₂ with
    | pos h _ => omega
    | neg _ h _ => omega
    | @more _ _ _ j _ _ _ hs =>
      have hj := ih _ _ hs
      have hk := bs_value_of_bu_length_pos hs
      have e1 : 2 ^ (7 * (n :: bs).length - 1) = 2 ^ 7 * 2 ^ (7 * bs.length - 1) := by
        rw [← Nat.pow_add]
        congr 1
        simp only [List.length_cons]
        omega
      have e2 : (2 : Int) ^ (7 * (n :: bs).length) = 2 ^ 7 * 2 ^ (7 * bs.length) := by
        rw [← Int.pow_add]
        congr 1
        simp only [List.length_cons]
        omega
      rw [e1, e2]
      exact bs_value_of_bu_step n m _ j _ h8 h7 hj

theorem _root_.Statements.bs_value_of_bu.solution : type_of% @Statements.bs_value_of_bu := by
  intro N M bs n i h₁ h₂
  exact bs_value_of_bu_aux h₁ M i h₂
