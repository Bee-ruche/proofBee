import Statements

theorem strip_pow (N : Nat) (hN : N > 7) : 2 ^ 6 ≤ 2 ^ (N - 1) :=
  Nat.pow_le_pow_right (by decide) (by omega)

theorem strip_pow_int (N : Nat) (hN : N > 7) : (64 : Int) ≤ 2 ^ (N - 1) := by
  have h := Int.ofNat_le.mpr (strip_pow N hN)
  rw [Int.natCast_pow, Int.natCast_pow] at h
  exact h

theorem strip_pos (N b : Nat) (i : Int) (hN : N > 7) (hb : b % 2 ^ 7 < 2 ^ 6) (hi : i = ((b % 2 ^ 7 : Nat) : Int)) :
    Statements.Bs N [b % 2 ^ 7] i := by
  rw [hi]
  exact Statements.Bs.pos hb (Nat.lt_of_lt_of_le hb (strip_pow N hN))

theorem strip_neg (N b : Nat) (i : Int) (hN : N > 7) (hb : 2 ^ 6 ≤ b % 2 ^ 7)
    (hi : i = ((b % 2 ^ 7 : Nat) : Int) - 2 ^ 7) : Statements.Bs N [b % 2 ^ 7] i := by
  rw [hi]
  have hp := strip_pow_int N hN
  exact Statements.Bs.neg hb (Nat.mod_lt _ (by decide)) (by omega)

theorem strip_base (N b last : Nat) (i : Int) (h : Statements.Bs N [b, last] i)
    (hr : (last = 0x00 ∧ b % 2 ^ 7 < 2 ^ 6) ∨ (last = 0x7F ∧ 2 ^ 6 ≤ b % 2 ^ 7)) :
    Statements.Bs N [b % 2 ^ 7] i := by
  cases h with
  | more h1 h2 h3 h4 =>
    cases h4 with
    | pos p1 p2 =>
      rcases hr with ⟨e, hb⟩ | ⟨e, hb⟩
      all_goals first
        | (exfalso; omega)
        | exact strip_pos N b _ h3 hb (by omega)
    | neg p1 p2 p3 =>
      rcases hr with ⟨e, hb⟩ | ⟨e, hb⟩
      all_goals first
        | (exfalso; omega)
        | exact strip_neg N b _ h3 hb (by omega)
    | more q1 q2 q3 q4 => cases q4

theorem _root_.Statements.bs_strip_sign.solution : type_of% @Statements.bs_strip_sign := by
  intro N init b last i h hr
  induction init generalizing N i with
  | nil => exact strip_base N b last i h hr
  | cons a t ih =>
    rw [List.cons_append] at h
    rw [List.cons_append]
    generalize hbs : t ++ [b, last] = bs at h
    cases h with
    | pos _ _ => simp at hbs
    | neg _ _ _ => simp at hbs
    | more h1 h2 h3 h4 =>
      subst hbs
      exact Statements.Bs.more h1 h2 h3 (ih _ _ h4)
