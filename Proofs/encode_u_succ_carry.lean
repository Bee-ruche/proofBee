import Statements

/-- Any fuel of at least `n` gives the same encoding of `n`. -/
theorem carryAux_fuel (f : Nat) : ∀ (g n : Nat), n ≤ f → n ≤ g →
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

/-- The encoding of a value of at least `2 ^ 7`: its low seven bits, then the encoding of the others. -/
theorem carry_step (n : Nat) (h : ¬ n < 2 ^ 7) :
    Statements.encodeU n = (n % 2 ^ 7 + 2 ^ 7) :: Statements.encodeU (n / 2 ^ 7) := by
  cases n with
  | zero => omega
  | succ m =>
    unfold Statements.encodeU
    simp only [Statements.encodeUAux, if_neg h]
    rw [carryAux_fuel m ((m + 1) / 2 ^ 7) ((m + 1) / 2 ^ 7) (by omega) (by omega)]

theorem _root_.Statements.encode_u_succ_carry.solution : type_of% @Statements.encode_u_succ_carry := by
  intro n h
  have hm : (n + 1) % 2 ^ 7 = 0 := by omega
  have hd : (n + 1) / 2 ^ 7 = n / 2 ^ 7 + 1 := by omega
  rw [carry_step (n + 1) (by omega), hm, hd]
