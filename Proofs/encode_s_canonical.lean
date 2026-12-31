import Statements

open Statements

/-- An encoding has at least one byte. -/
theorem canonS_length_pos {N : Nat} {bs : List Nat} {i : Int} (h : Bs N bs i) : 0 < bs.length := by
  cases h <;> exact Nat.succ_pos _

/-- Where the value fits the last byte's seven bits, the encoder writes one byte, whatever its fuel. -/
theorem canonS_one (fuel : Nat) (i : Int) (h₁ : -64 ≤ i) (h₂ : i < 64) :
    encodeSAux fuel i = [(i % 128).toNat] := by
  cases fuel with
  | zero => rfl
  | succ f =>
    have h : -2 ^ 6 ≤ i ∧ i < 2 ^ 6 := by omega
    show (if -2 ^ 6 ≤ i ∧ i < 2 ^ 6 then [(i % 2 ^ 7).toNat]
      else ((i % 2 ^ 7).toNat + 2 ^ 7) :: encodeSAux f (i / 2 ^ 7)) = _
    rw [if_pos h]
    rfl

/-- Elsewhere it writes the low seven bits and goes on with the rest. -/
theorem canonS_more (f : Nat) (i : Int) (h : ¬ (-64 ≤ i ∧ i < 64)) :
    encodeSAux (f + 1) i = ((i % 128).toNat + 128) :: encodeSAux f (i / 128) := by
  have h' : ¬ (-2 ^ 6 ≤ i ∧ i < 2 ^ 6) := by omega
  show (if -2 ^ 6 ≤ i ∧ i < 2 ^ 6 then [(i % 2 ^ 7).toNat]
    else ((i % 2 ^ 7).toNat + 2 ^ 7) :: encodeSAux f (i / 2 ^ 7)) = _
  rw [if_neg h']
  rfl

/-- The statement for the encoder's loop, with any fuel of at least `i.natAbs`. -/
theorem canonS_aux {N : Nat} {bs : List Nat} {i : Int} (h : Bs N bs i) :
    ∀ fuel : Nat, i.natAbs ≤ fuel → bs.length ≤ (encodeSAux fuel i).length → bs = encodeSAux fuel i := by
  induction h with
  | @pos N n h₁ h₂ =>
    intro fuel hf hl
    rw [canonS_one fuel _ (by omega) (by omega)]
    have e : ((n : Int) % 128).toNat = n := by omega
    rw [e]
  | @neg N n h₁ h₂ h₃ =>
    intro fuel hf hl
    rw [canonS_one fuel _ (by omega) (by omega)]
    have e : (((n : Int) - 2 ^ 7) % 128).toNat = n := by omega
    rw [e]
  | @more N n bs i h₁ h₂ h₃ hb ih =>
    intro fuel hf hl
    have hpos := canonS_length_pos hb
    rcases Classical.em (-64 ≤ 2 ^ 7 * i + ((n : Int) - 2 ^ 7) ∧ 2 ^ 7 * i + ((n : Int) - 2 ^ 7) < 64) with hr | hr
    rw [canonS_one fuel _ hr.left hr.right] at hl
    simp only [List.length_cons, List.length_nil] at hl
    omega
    cases fuel with
    | zero => omega
    | succ f =>
      rw [canonS_more f _ hr] at hl
      rw [canonS_more f _ hr]
      have e₁ : ((2 ^ 7 * i + ((n : Int) - 2 ^ 7)) % 128).toNat + 128 = n := by omega
      have e₂ : (2 ^ 7 * i + ((n : Int) - 2 ^ 7)) / 128 = i := by omega
      rw [e₂] at hl
      rw [e₁, e₂]
      simp only [List.length_cons] at hl
      rw [← ih f (by omega) (by omega)]

theorem _root_.Statements.encode_s_canonical.solution : type_of% @Statements.encode_s_canonical := by
  intro N bs i h hl
  exact canonS_aux h i.natAbs (Nat.le_refl _) hl
