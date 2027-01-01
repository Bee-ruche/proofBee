import Statements

/-- An encoding is never empty. -/
theorem encode_u_minimal_length_pos {N : Nat} {bs : List Nat} {n : Nat} (h : Statements.Bu N bs n) :
    0 < bs.length := by
  cases h <;> simp

/-- A byte put before a list that is not empty leaves its last byte as it was. -/
theorem encode_u_minimal_getLast_cons (b : Nat) (bs : List Nat) (h : 0 < bs.length) :
    (b :: bs).getLast? = bs.getLast? := by
  cases bs with
  | nil => exact absurd h (by decide)
  | cons c cs => exact List.getLast?_cons_cons

/-- Every encoding of 0 ends with 0x00. -/
theorem encode_u_minimal_zero {N : Nat} {bs : List Nat} {n : Nat} (h : Statements.Bu N bs n) :
    n = 0 → bs.getLast? = some 0 := by
  induction h with
  | last h7 hN =>
    intro h0
    rw [h0]
    rfl
  | more h8 h7 hN hb ih =>
    intro h0
    rw [encode_u_minimal_getLast_cons _ _ (encode_u_minimal_length_pos hb)]
    exact ih (by omega)

/-- Whatever the fuel, the encoder's loop does not end with 0x00 when it starts from a value other than 0. -/
theorem encode_u_minimal_loop_last (fuel : Nat) :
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
    rw [if_neg (Nat.not_lt.mpr hge)] at h
    have hrec := ih (n / 2 ^ 7) (Nat.div_pos hge (by decide))
    rcases Nat.eq_zero_or_pos (Statements.encodeUAux fuel (n / 2 ^ 7)).length with hl | hl
    cases fuel with
    | zero => simp [Statements.encodeUAux] at hl
    | succ f =>
      unfold Statements.encodeUAux at hl
      split at hl <;> simp at hl
    rw [encode_u_minimal_getLast_cons _ _ hl] at h
    exact hrec h

/-- An encoding of one byte, or whose last byte is not 0x00, is the loop's, with any fuel of at least the value. -/
theorem encode_u_minimal_aux {N : Nat} {bs : List Nat} {n : Nat} (h : Statements.Bu N bs n) :
    ∀ fuel : Nat, n ≤ fuel → (bs.length = 1 ∨ bs.getLast? ≠ some 0) →
      bs = Statements.encodeUAux fuel n := by
  induction h with
  | last h7 hN =>
    intro fuel hf hl
    cases fuel with
    | zero => rfl
    | succ f => rw [Statements.encodeUAux, if_pos h7]
  | more h8 h7 hN hb ih =>
    intro fuel hf hl
    rename_i b m bs'
    have hpos := encode_u_minimal_length_pos hb
    have hlast : bs'.getLast? ≠ some 0 := by
      rcases hl with hl | hl
      simp only [List.length_cons] at hl
      omega
      rw [encode_u_minimal_getLast_cons _ _ hpos] at hl
      exact hl
    have hm : m ≠ 0 := fun h0 => hlast (encode_u_minimal_zero hb h0)
    cases fuel with
    | zero => omega
    | succ f =>
      have hv : ¬ (2 ^ 7 * m + (b - 2 ^ 7)) < 2 ^ 7 := by omega
      have hmod : (2 ^ 7 * m + (b - 2 ^ 7)) % 2 ^ 7 + 2 ^ 7 = b := by omega
      have hdiv : (2 ^ 7 * m + (b - 2 ^ 7)) / 2 ^ 7 = m := by omega
      rw [Statements.encodeUAux, if_neg hv, hmod, hdiv, ← ih f (by omega) (Or.inr hlast)]

theorem _root_.Statements.encode_u_minimal.solution : type_of% @Statements.encode_u_minimal := by
  intro N bs n h
  constructor
  intro he
  rcases Nat.eq_zero_or_pos n with h0 | h0
  rw [he, h0]
  exact Or.inl rfl
  rw [he]
  exact Or.inr (encode_u_minimal_loop_last n n h0)
  intro hl
  exact encode_u_minimal_aux h n (Nat.le_refl n) hl
