import Statements

/-- The statement for the encoder's loop, with any fuel of at least the value. -/
theorem bu_padded_aux {N : Nat} {bs : List Nat} {n : Nat} (h : Statements.Bu N bs n) :
    ∀ fuel : Nat, n ≤ fuel → bs = Statements.encodeUAux fuel n ∨
      Exists fun init : List Nat => Exists fun last : Nat => Exists fun k : Nat =>
        Statements.encodeUAux fuel n = init ++ [last] ∧
          bs = init ++ [last + 2 ^ 7] ++ List.replicate k 0x80 ++ [0x00] := by
  induction h with
  | last h7 hN =>
    intro fuel hf
    apply Or.inl
    cases fuel with
    | zero => rfl
    | succ f => rw [Statements.encodeUAux, if_pos h7]
  | more h8 h7 hN hb ih =>
    intro fuel hf
    rename_i b m bs'
    rcases Nat.lt_or_ge (2 ^ 7 * m + (b - 2 ^ 7)) (2 ^ 7) with hv | hv
    -- The value is below 2^7: the rest encodes 0.
    have hm : m = 0 := by omega
    subst hm
    have henc : Statements.encodeUAux fuel (2 ^ 7 * 0 + (b - 2 ^ 7)) = [b - 2 ^ 7] := by
      cases fuel with
      | zero => rw [Statements.encodeUAux, Nat.mul_zero, Nat.zero_add]
      | succ f => rw [Statements.encodeUAux, if_pos hv, Nat.mul_zero, Nat.zero_add]
    have hbyte : b - 2 ^ 7 + 2 ^ 7 = b := by omega
    apply Or.inr
    rcases ih 0 (Nat.le_refl 0) with h0 | ⟨init, last, k, h1, h2⟩
    exact ⟨[], b - 2 ^ 7, 0, henc, by rw [h0, hbyte]; rfl⟩
    cases init with
    | nil =>
      injection h1 with e1 e2
      subst e1
      exact ⟨[], b - 2 ^ 7, k + 1, henc, by rw [h2, hbyte]; rfl⟩
    | cons c init =>
      injection h1 with e1 e2
      exact absurd e2.symm (by simp)
    -- Otherwise the encoder writes the same first byte, and it goes in front.
    cases fuel with
    | zero => omega
    | succ f =>
      have hmod : (2 ^ 7 * m + (b - 2 ^ 7)) % 2 ^ 7 + 2 ^ 7 = b := by omega
      have hdiv : (2 ^ 7 * m + (b - 2 ^ 7)) / 2 ^ 7 = m := by omega
      rw [Statements.encodeUAux, if_neg (Nat.not_lt.mpr hv), hmod, hdiv]
      rcases ih f (by omega) with h0 | ⟨init, last, k, h1, h2⟩
      exact Or.inl (by rw [← h0])
      exact Or.inr ⟨b :: init, last, k, by rw [h1]; rfl, by rw [h2]; rfl⟩

theorem _root_.Statements.bu_padded.solution : type_of% @Statements.bu_padded := by
  intro N bs n h
  exact bu_padded_aux h n (Nat.le_refl n)
