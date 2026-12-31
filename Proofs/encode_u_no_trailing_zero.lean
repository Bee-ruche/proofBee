import Statements

/-- Whatever the fuel, the encoder's loop never ends with 0 when it starts from a value other than 0. -/
theorem encodeUAux_getLast_ne_zero (fuel : Nat) :
    ∀ n : Nat, 0 < n → (Statements.encodeUAux fuel n).getLast? ≠ some 0 := by
  induction fuel with
  | zero =>
    intro n hn h
    simp [Statements.encodeUAux] at h
    omega
  | succ fuel ih =>
    intro n hn h
    unfold Statements.encodeUAux at h
    rcases Nat.lt_or_ge n (2 ^ 7) with hlt | hge
    rw [if_pos hlt] at h
    simp at h
    omega
    rw [if_neg (Nat.not_lt.mpr hge), List.getLast?_cons] at h
    have hdiv : 0 < n / 2 ^ 7 := Nat.div_pos hge (by decide)
    have hrec := ih (n / 2 ^ 7) hdiv
    generalize (Statements.encodeUAux fuel (n / 2 ^ 7)).getLast? = r at h hrec
    cases r with
    | none =>
      simp at h
    | some b =>
      simp at h
      exact hrec (congrArg some h)

theorem _root_.Statements.encode_u_no_trailing_zero.solution : type_of% @Statements.encode_u_no_trailing_zero := by
  intro n h
  exact encodeUAux_getLast_ne_zero n n (Nat.lt_of_lt_of_le (by decide) h)
