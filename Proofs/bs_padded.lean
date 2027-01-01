import Statements

/-- A value of seven signed bits is written on one byte, whatever the fuel. -/
theorem bs_padded_short (fuel : Nat) (i : Int) (h : -2 ^ 6 ≤ i ∧ i < 2 ^ 6) :
    Statements.encodeSAux fuel i = [(i % 2 ^ 7).toNat] := by
  cases fuel with
  | zero => rfl
  | succ f => rw [Statements.encodeSAux, if_pos h]

/-- The statement for the encoder's loop, with any fuel that bounds the value. -/
theorem bs_padded_aux {N : Nat} {bs : List Nat} {i : Int} (h : Statements.Bs N bs i) :
    ∀ fuel : Nat, i.natAbs ≤ fuel → bs = Statements.encodeSAux fuel i ∨
      Exists fun init : List Nat => Exists fun last : Nat => Exists fun k : Nat =>
        Statements.encodeSAux fuel i = init ++ [last] ∧
          bs = init ++ [last + 2 ^ 7] ++ List.replicate k (if last < 2 ^ 6 then 0x80 else 0xFF) ++
            [if last < 2 ^ 6 then 0x00 else 0x7F] := by
  induction h with
  | @pos N n h₁ h₂ =>
    intro fuel _
    have e : ((n : Int) % 2 ^ 7).toNat = n := by omega
    exact Or.inl (by rw [bs_padded_short fuel _ (by omega), e])
  | @neg N n h₁ h₂ h₃ =>
    intro fuel _
    have e : (((n : Int) - 2 ^ 7) % 2 ^ 7).toNat = n := by omega
    exact Or.inl (by rw [bs_padded_short fuel _ (by omega), e])
  | @more N b bs j h₁ h₂ h₃ h₄ ih =>
    intro fuel hf
    rcases Classical.em (-2 ^ 6 ≤ 2 ^ 7 * j + ((b : Int) - 2 ^ 7) ∧
      2 ^ 7 * j + ((b : Int) - 2 ^ 7) < 2 ^ 6) with s | s
    -- The value fits seven signed bits: the rest encodes 0 or -1, by the sign bit of the first byte.
    have e : ((2 ^ 7 * j + ((b : Int) - 2 ^ 7)) % 2 ^ 7).toNat = b - 2 ^ 7 := by omega
    have hb : b - 2 ^ 7 + 2 ^ 7 = b := by omega
    have hj : (j % 2 ^ 7).toNat = if b - 2 ^ 7 < 2 ^ 6 then 0x00 else 0x7F := by
      split <;> omega
    have hi := ih j.natAbs (Nat.le_refl _)
    rw [bs_padded_short _ j (by omega), hj] at hi
    rw [bs_padded_short fuel _ s, e]
    apply Or.inr
    rcases hi with h0 | ⟨init, last, k, g₁, g₂⟩
    exact ⟨[], b - 2 ^ 7, 0, rfl, by rw [h0, hb]; rfl⟩
    cases init with
    | nil =>
      injection g₁ with g₃ _
      refine ⟨[], b - 2 ^ 7, k + 1, rfl, ?_⟩
      rw [g₂, ← g₃, hb]
      rcases Nat.lt_or_ge (b - 2 ^ 7) (2 ^ 6) with c | c
      simp [if_pos c, List.replicate_succ]
      simp [if_neg (Nat.not_lt.mpr c), List.replicate_succ]
    | cons c init =>
      injection g₁ with _ g₃
      exact absurd g₃.symm (by simp)
    -- Otherwise the encoder writes the same first byte, and it goes in front.
    cases fuel with
    | zero => omega
    | succ f =>
      have q : (2 ^ 7 * j + ((b : Int) - 2 ^ 7)) / 2 ^ 7 = j := by omega
      have r : ((2 ^ 7 * j + ((b : Int) - 2 ^ 7)) % 2 ^ 7).toNat + 2 ^ 7 = b := by omega
      rw [Statements.encodeSAux, if_neg s, q, r]
      rcases ih f (by omega) with h0 | ⟨init, last, k, g₁, g₂⟩
      exact Or.inl (by rw [← h0])
      exact Or.inr ⟨b :: init, last, k, by rw [g₁]; rfl, by rw [g₂]; rfl⟩

theorem _root_.Statements.bs_padded.solution : type_of% @Statements.bs_padded := by
  intro N bs i h
  exact bs_padded_aux h i.natAbs (Nat.le_refl _)
