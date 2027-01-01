import Statements

open Statements

/-- The signed encoder's loop writes at least one byte. -/
theorem bsel_length_pos (f : Nat) (i : Int) : 1 ≤ (encodeSAux f i).length := by
  cases f with
  | zero => simp [encodeSAux]
  | succ f =>
    unfold encodeSAux
    split <;> simp

/-- A value that fits seven bits takes one byte, whatever the fuel. -/
theorem bsel_length_small (f : Nat) (i : Int) (h₁ : -2 ^ 6 ≤ i) (h₂ : i < 2 ^ 6) :
    (encodeSAux f i).length = 1 := by
  cases f with
  | zero => simp [encodeSAux]
  | succ f =>
    unfold encodeSAux
    rw [if_pos (And.intro h₁ h₂)]
    rfl

/-- Any other value takes one byte more than its quotient by 2^7. -/
theorem bsel_length_large (f : Nat) (i : Int) (h : ¬ (-2 ^ 6 ≤ i ∧ i < 2 ^ 6)) :
    (encodeSAux (f + 1) i).length = (encodeSAux f (i / 2 ^ 7)).length + 1 := by
  rw [encodeSAux, if_neg h]
  rfl

/-- One continuation byte in front of an encoding of the quotient. -/
theorem bsel_cons (N : Nat) (i : Int) (bs : List Nat) (hN : N > 7) (h : Bs (N - 7) bs (i / 2 ^ 7)) :
    Bs N (((i % 2 ^ 7).toNat + 2 ^ 7) :: bs) i := by
  have h' := Bs.more (n := (i % 2 ^ 7).toNat + 2 ^ 7) (by omega) (by omega) hN h
  have e : 2 ^ 7 * (i / 2 ^ 7) + ((((i % 2 ^ 7).toNat + 2 ^ 7 : Nat) : Int) - 2 ^ 7) = i := by omega
  rw [e] at h'
  exact h'

/-- The one-byte encoding of a value that fits seven bits. -/
theorem bsel_one (N : Nat) (i : Int) (hi₁ : -2 ^ (N - 1) ≤ i) (hi₂ : i < 2 ^ (N - 1))
    (h₁ : -2 ^ 6 ≤ i) (h₂ : i < 2 ^ 6) : Bs N [(i % 2 ^ 7).toNat] i := by
  rcases Int.lt_or_le i 0 with h | h
  focus
    have h' := Bs.neg (N := N) (n := (i % 2 ^ 7).toNat) (by omega) (by omega) (by omega)
    have e : (((i % 2 ^ 7).toNat : Nat) : Int) - 2 ^ 7 = i := by omega
    rw [e] at h'
    exact h'
  have hp : ((2 ^ (N - 1) : Nat) : Int) = 2 ^ (N - 1) := by simp
  have h' := Bs.pos (N := N) (n := (i % 2 ^ 7).toNat) (by omega) (by omega)
  have e : (((i % 2 ^ 7).toNat : Nat) : Int) = i := by omega
  rw [e] at h'
  exact h'

/-- The statement for the encoder's loop, with any fuel that is enough for the value. -/
theorem bsel_aux (k : Nat) : ∀ (f N : Nat) (i : Int), i.natAbs ≤ f → -2 ^ (N - 1) ≤ i → i < 2 ^ (N - 1) →
    (encodeSAux f i).length ≤ k → k ≤ (N + 6) / 7 → Exists fun bs => bs.length = k ∧ Bs N bs i := by
  induction k with
  | zero =>
    intro f N i _ _ _ h _
    have := bsel_length_pos f i
    omega
  | succ k ih =>
    intro f N i hf hi₁ hi₂ h hk
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    focus
      subst hk0
      have hs : -2 ^ 6 ≤ i ∧ i < 2 ^ 6 := by
        rcases Classical.em (-2 ^ 6 ≤ i ∧ i < 2 ^ 6) with hs | hs
        exact hs
        cases f with
        | zero => omega
        | succ f =>
          rw [bsel_length_large f i hs] at h
          have := bsel_length_pos f (i / 2 ^ 7)
          omega
      exact ⟨[(i % 2 ^ 7).toNat], rfl, bsel_one N i hi₁ hi₂ hs.left hs.right⟩
    have hN : N > 7 := by omega
    have hp : (2 : Int) ^ (N - 1) = 2 ^ (N - 7 - 1) * 2 ^ 7 := by
      rw [← Int.pow_add]
      have e : N - 1 = N - 7 - 1 + 7 := by omega
      rw [← e]
    rw [hp] at hi₁ hi₂
    have hq : Exists fun bs => bs.length = k ∧ Bs (N - 7) bs (i / 2 ^ 7) := by
      rcases Classical.em (-2 ^ 6 ≤ i ∧ i < 2 ^ 6) with hs | hs
      focus
        have hl := bsel_length_small f (i / 2 ^ 7) (by omega) (by omega)
        exact ih f (N - 7) (i / 2 ^ 7) (by omega) (by omega) (by omega) (by omega) (by omega)
      cases f with
      | zero => omega
      | succ f =>
        rw [bsel_length_large f i hs] at h
        exact ih f (N - 7) (i / 2 ^ 7) (by omega) (by omega) (by omega) (by omega) (by omega)
    obtain ⟨bs, hl, hb⟩ := hq
    exact ⟨((i % 2 ^ 7).toNat + 2 ^ 7) :: bs, by rw [List.length_cons, hl], bsel_cons N i bs hN hb⟩

theorem _root_.Statements.bs_every_length.solution : type_of% @Statements.bs_every_length := by
  intro N i k hi₁ hi₂ h₁ h₂
  exact bsel_aux k i.natAbs N i (Nat.le_refl _) hi₁ hi₂ h₁ h₂
