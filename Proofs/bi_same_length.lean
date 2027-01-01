import Statements

-- A proof file imports no other, so the three facts used here are proved again, as this project's proofs of
-- bs_value_range, inv_signed_injective and bs_same_length prove them.

-- By induction on the derivation. A single byte is within the range by its side condition; for a longer encoding,
-- `2 ^ (N - 1) = 2 ^ (N - 7 - 1) * 2 ^ 7`, and the low seven bits add less than `2 ^ 7`.
theorem biSameLengthRange : ∀ (N : Nat) (bs : List Nat) (i : Int),
    Statements.Bs N bs i → -2 ^ (N - 1) ≤ i ∧ i < 2 ^ (N - 1) := by
  intro N bs i h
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

theorem biSameLengthInj : type_of% @Statements.inv_signed_injective := by
  intro N i j hN hi₁ hi₂ hj₁ hj₂ h
  have hp : (2 : Int) ^ N = 2 ^ (N - 1) * 2 := by
    have e : (2 : Int) ^ (N - 1 + 1) = 2 ^ (N - 1) * 2 := Int.pow_succ 2 (N - 1)
    rw [Nat.sub_add_cancel hN] at e
    exact e
  unfold Statements.invSigned at h
  rw [hp] at h
  generalize (2 : Int) ^ (N - 1) = p at hi₁ hi₂ hj₁ hj₂ h
  split at h <;> split at h <;> omega

/-- The statement with the two values apart and an equation between them, as the induction needs it. -/
theorem biSameLengthAux {N : Nat} {bs : List Nat} {i : Int} (h₁ : Statements.Bs N bs i) :
    ∀ (M : Nat) (cs : List Nat) (j : Int), Statements.Bs M cs j → i = j → bs.length = cs.length → bs = cs := by
  induction h₁ with
  | pos a b =>
    intro M cs j h₂ hij hl
    cases h₂ with
    | pos c d =>
      refine congrArg (fun x => [x]) ?_
      omega
    | neg c d e => exfalso; omega
    | more c d e f => cases f <;> simp at hl
  | neg a b c =>
    intro M cs j h₂ hij hl
    cases h₂ with
    | pos d e => exfalso; omega
    | neg d e f =>
      refine congrArg (fun x => [x]) ?_
      omega
    | more d e f g => cases g <;> simp at hl
  | more a b c d ih =>
    intro M cs j h₂ hij hl
    cases h₂ with
    | pos e f => cases d <;> simp at hl
    | neg e f g => cases d <;> simp at hl
    | more e f g k =>
      have hs := ih _ _ _ k (by omega) (Nat.succ.inj hl)
      rw [hs]
      refine congrArg (fun x => x :: _) ?_
      omega

theorem _root_.Statements.bi_same_length.solution : type_of% @Statements.bi_same_length := by
  intro N bs cs n hN h₁ h₂ hl
  obtain ⟨i, hi, hn⟩ := h₁
  obtain ⟨j, hj, hm⟩ := h₂
  obtain ⟨li, ui⟩ := biSameLengthRange N bs i hi
  obtain ⟨lj, uj⟩ := biSameLengthRange N cs j hj
  have e : i = j := biSameLengthInj N i j hN li ui lj uj (hn.symm.trans hm)
  exact biSameLengthAux hi N cs j hj e hl
