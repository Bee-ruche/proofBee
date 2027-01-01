import Statements

/-- A sequence gives at most one signed value. -/
theorem bi_value_mod_unique (N M : Nat) (bs : List Nat) (i j : Int) (h₁ : Statements.Bs N bs i)
    (h₂ : Statements.Bs M bs j) : i = j := by
  induction h₁ generalizing M j with
  | pos h _ =>
    cases h₂ with
    | pos _ _ => rfl
    | neg _ _ _ => omega
    | more _ _ _ _ => omega
  | neg h h' _ =>
    cases h₂ with
    | pos _ _ => omega
    | neg _ _ _ => rfl
    | more _ _ _ _ => omega
  | more _ h _ _ ih =>
    cases h₂ with
    | pos _ _ => omega
    | neg _ _ _ => omega
    | more _ _ _ hb => rw [ih _ _ hb]

/-- The signed value is in the range of `sN(N)`. -/
theorem bi_value_mod_range (N : Nat) (bs : List Nat) (i : Int) (h : Statements.Bs N bs i) :
    -2 ^ (N - 1) ≤ i ∧ i < 2 ^ (N - 1) := by
  induction h with
  | @pos N n h1 h2 =>
    have h3 : (n : Int) < 2 ^ (N - 1) := by exact_mod_cast h2
    omega
  | @neg N n h1 h2 h3 =>
    have h4 : (0 : Int) < 2 ^ (N - 1) := Int.pow_pos (by decide)
    omega
  | @more N n bs i h1 h2 h3 _ ih =>
    have e : N - 1 = (N - 7 - 1) + 7 := by omega
    have p : (2 : Int) ^ (N - 1) = 2 ^ (N - 7 - 1) * 2 ^ 7 := by
      rw [e, Int.pow_add]
    rw [p]
    obtain ⟨l, u⟩ := ih
    generalize (2 : Int) ^ (N - 7 - 1) = q at l u
    omega

-- The two derivations give one signed value `i`. For `N = 0` both sides are 0; otherwise `2 ^ N = 2 ^ (N - 1) * 2`,
-- and `i`, or `i + 2 ^ N` when `i` is negative, is the remainder since it lies in `[0, 2 ^ N)`.
theorem _root_.Statements.bi_value_mod.solution : type_of% @Statements.bi_value_mod := by
  intro N bs i n h₁ h₂
  obtain ⟨j, hj, hn⟩ := h₂
  have hij := bi_value_mod_unique _ _ _ _ _ h₁ hj
  subst hij
  obtain ⟨l, u⟩ := bi_value_mod_range _ _ _ h₁
  subst hn
  unfold Statements.invSigned
  cases N with
  | zero =>
    simp at l u
    split <;> simp <;> omega
  | succ k =>
    have p : (2 : Int) ^ (k + 1) = 2 ^ k * 2 := Int.pow_succ 2 k
    rw [Nat.add_sub_cancel] at l u
    rw [p]
    generalize (2 : Int) ^ k = q at l u
    split
    · rw [Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    · rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
      omega
