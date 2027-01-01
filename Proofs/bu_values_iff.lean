import Statements

namespace BuValuesIff
open Statements

/-- A width above 7 splits off one group of seven bits. -/
theorem pow_split (N : Nat) (h : N > 7) : 2 ^ N = 2 ^ (N - 7) * 2 ^ 7 := by
  rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt h)]

/-- The value of an encoding of width `N` is below `2 ^ N`. -/
theorem value_lt {N n : Nat} {bs : List Nat} (h : Bu N bs n) : n < 2 ^ N := by
  induction h with
  | last _ h2 => exact h2
  | more h1 h2 h3 _ ih =>
    have e := pow_split _ h3
    omega

/-- The encoder's loop is valid with any fuel of at least the value. -/
theorem aux_valid (fuel : Nat) : ∀ N n : Nat, n ≤ fuel → n < 2 ^ N → Bu N (encodeUAux fuel n) n := by
  induction fuel with
  | zero =>
    intro N n hf hn
    exact Bu.last (by omega) hn
  | succ fuel ih =>
    intro N n hf hn
    rcases Nat.lt_or_ge n (2 ^ 7) with h | h
    rw [encodeUAux, if_pos h]
    exact Bu.last h hn
    rw [encodeUAux, if_neg (Nat.not_lt_of_le h)]
    have hN : N > 7 := by
      apply Nat.lt_of_not_le
      intro hle
      have hp : 2 ^ N ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) hle
      omega
    have e := pow_split N hN
    have hb := Bu.more (N := N) (n := n % 2 ^ 7 + 2 ^ 7) (by omega) (by omega) hN
      (ih (N - 7) (n / 2 ^ 7) (by omega) (by omega))
    have hv : 2 ^ 7 * (n / 2 ^ 7) + (n % 2 ^ 7 + 2 ^ 7 - 2 ^ 7) = n := by omega
    rw [hv] at hb
    exact hb

end BuValuesIff

theorem _root_.Statements.bu_values_iff.solution : type_of% @Statements.bu_values_iff := by
  intro N n
  constructor
  intro ⟨bs, h⟩
  exact BuValuesIff.value_lt h
  intro h
  exact ⟨Statements.encodeU n, BuValuesIff.aux_valid n N n (Nat.le_refl n) h⟩
