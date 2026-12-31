import Statements

open Statements in
/-- `Bs.more`, its value given by an equation. -/
theorem bsPadSign_more {N n : Nat} {bs : List Nat} {i j : Int} (h₁ : n < 2 ^ 8) (h₂ : n ≥ 2 ^ 7) (h₃ : N > 7)
    (h : Bs (N - 7) bs i) (hj : j = 2 ^ 7 * i + ((n : Int) - 2 ^ 7)) : Bs N (n :: bs) j := by
  subst hj
  exact Bs.more h₁ h₂ h₃ h

open Statements in
/-- The one-byte case: the last byte, made a continuation, then the byte of its sign. -/
theorem bsPadSign_one {N last : Nat} {i : Int} (h : Bs N [last] i) (room : 7 < N) :
    Bs N [last + 2 ^ 7, if last < 2 ^ 6 then 0x00 else 0x7F] i := by
  cases h with
  | pos h₁ h₂ =>
    rw [if_pos h₁]
    have h0 : Bs (N - 7) [0] ((0 : Nat) : Int) := Bs.pos (by omega) (Nat.two_pow_pos _)
    exact bsPadSign_more (by omega) (by omega) room h0 (by omega)
  | neg h₁ h₂ h₃ =>
    rw [if_neg (by omega)]
    have hp : (0 : Int) < 2 ^ (N - 7 - 1) := Int.pow_pos (by omega)
    have h1 : Bs (N - 7) [127] (((127 : Nat) : Int) - 2 ^ 7) := Bs.neg (by omega) (by omega) (by omega)
    exact bsPadSign_more (by omega) (by omega) room h1 (by omega)
  | more _ _ _ h => cases h

open Statements in
/-- The padding, by induction on the bytes before the last. -/
theorem bsPadSign_all (last : Nat) (init : List Nat) : ∀ (N : Nat) (i : Int), Bs N (init ++ [last]) i →
    7 * (init.length + 1) < N → Bs N (init ++ [last + 2 ^ 7, if last < 2 ^ 6 then 0x00 else 0x7F]) i := by
  induction init with
  | nil =>
    intro N i h room
    exact bsPadSign_one h (by simpa using room)
  | cons b init ih =>
    intro N i h room
    rw [List.length_cons] at room
    rw [List.cons_append] at h
    rw [List.cons_append]
    generalize hbs : init ++ [last] = bs at h
    cases h with
    | pos _ _ => simp at hbs
    | neg _ _ _ => simp at hbs
    | more h₁ h₂ h₃ h =>
      subst hbs
      exact Bs.more h₁ h₂ h₃ (ih _ _ h (by omega))

theorem _root_.Statements.bs_pad_sign.solution : type_of% @Statements.bs_pad_sign := by
  intro N init last i h room
  exact bsPadSign_all last init N i h room
