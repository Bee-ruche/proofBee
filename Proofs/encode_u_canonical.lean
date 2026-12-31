import Statements

/-- An encoding is never empty. -/
theorem encode_u_canonical_length_pos {N : Nat} {bs : List Nat} {n : Nat} (h : Statements.Bu N bs n) :
    0 < bs.length := by
  cases h <;> simp

/-- The statement for the encoder's loop, with any fuel of at least the value. -/
theorem encode_u_canonical_aux {N : Nat} {bs : List Nat} {n : Nat} (h : Statements.Bu N bs n) :
    ∀ fuel : Nat, n ≤ fuel → bs.length ≤ (Statements.encodeUAux fuel n).length →
      bs = Statements.encodeUAux fuel n := by
  induction h with
  | last h7 hN =>
    intro fuel hf hl
    cases fuel with
    | zero => rfl
    | succ f => rw [Statements.encodeUAux, if_pos h7]
  | more h8 h7 hN hb ih =>
    intro fuel hf hl
    have hpos := encode_u_canonical_length_pos hb
    cases fuel with
    | zero =>
      simp only [Statements.encodeUAux, List.length_cons, List.length_nil] at hl
      omega
    | succ f =>
      rename_i b m bs'
      rcases Nat.lt_or_ge (2 ^ 7 * m + (b - 2 ^ 7)) (2 ^ 7) with hv | hv
      rw [Statements.encodeUAux, if_pos hv] at hl
      simp only [List.length_cons, List.length_nil] at hl
      omega
      have hmod : (2 ^ 7 * m + (b - 2 ^ 7)) % 2 ^ 7 + 2 ^ 7 = b := by omega
      have hdiv : (2 ^ 7 * m + (b - 2 ^ 7)) / 2 ^ 7 = m := by omega
      rw [Statements.encodeUAux, if_neg (Nat.not_lt.mpr hv), hmod, hdiv] at hl
      rw [Statements.encodeUAux, if_neg (Nat.not_lt.mpr hv), hmod, hdiv]
      simp only [List.length_cons] at hl
      rw [← ih f (by omega) (by omega)]

theorem _root_.Statements.encode_u_canonical.solution : type_of% @Statements.encode_u_canonical := by
  intro N bs n h hl
  exact encode_u_canonical_aux h n (Nat.le_refl n) hl
