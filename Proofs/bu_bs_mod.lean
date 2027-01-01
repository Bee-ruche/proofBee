import Statements

/-- The unsigned value of a sequence of `k` bytes is below `2 ^ (7 * k)`, and the signed value of the same sequence is
either that value or that value less `2 ^ (7 * k)`. -/
theorem bu_bs_mod_aux {N : Nat} {bs : List Nat} {n : Nat} (h₁ : Statements.Bu N bs n) :
    ∀ (M : Nat) (i : Int), Statements.Bs M bs i →
      (n : Int) < 2 ^ (7 * bs.length) ∧ (i = (n : Int) ∨ i = (n : Int) - 2 ^ (7 * bs.length)) := by
  induction h₁ with
  | last hn hN =>
    intro M i h₂
    have e : (2 : Int) ^ (7 * 1) = 128 := by decide
    simp only [List.length_cons, List.length_nil, Nat.zero_add, e]
    cases h₂ with
    | pos h h' => omega
    | neg h h' h'' => omega
    | more h h' h'' h''' => omega
  | @more N n m bs hn hn' hN hb ih =>
    intro M i h₂
    have e : (2 : Int) ^ (7 * (bs.length + 1)) = 2 ^ (7 * bs.length) * 128 := by
      rw [Nat.mul_add, Int.pow_add]
      rfl
    simp only [List.length_cons, e]
    cases h₂ with
    | pos h h' => omega
    | neg h h' h'' => omega
    | more h h' h'' h''' =>
      have hi := ih _ _ h'''
      omega

theorem _root_.Statements.bu_bs_mod.solution : type_of% @Statements.bu_bs_mod := by
  intro N M bs n i h₁ h₂
  have h := bu_bs_mod_aux h₁ M i h₂
  have h0 : (0 : Int) ≤ (n : Int) := Int.natCast_nonneg n
  rcases h.right with e | e
  all_goals rw [e]
  exact (Int.emod_eq_of_lt h0 h.left).symm
  rw [Int.sub_emod_right]
  exact (Int.emod_eq_of_lt h0 h.left).symm
