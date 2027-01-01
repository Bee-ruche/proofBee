import Statements

open Statements

/-- The second rule read backwards: an encoding whose first byte is followed by another one. -/
theorem strip_inv {N n b : Nat} {bs l : List Nat} (h : Bu N l n) (hl : l = b :: bs) (hne : bs ≠ []) :
    b < 2 ^ 8 ∧ b ≥ 2 ^ 7 ∧ N > 7 ∧ ∃ m, Bu (N - 7) bs m ∧ n = 2 ^ 7 * m + (b - 2 ^ 7) := by
  cases h with
  | last h1 h2 =>
    injection hl with e1 e2
    exact absurd e2.symm hne
  | more h1 h2 h3 h4 =>
    injection hl with e1 e2
    subst e1
    subst e2
    exact ⟨h1, h2, h3, _, h4, rfl⟩

/-- The one-byte encoding 0x00 has the value 0. -/
theorem strip_zero {N m : Nat} {l : List Nat} (h : Bu N l m) (hl : l = [0]) : m = 0 := by
  cases h with
  | last h1 h2 =>
    injection hl
  | more h1 h2 h3 h4 =>
    exfalso
    injection hl with e1 e2
    omega

theorem strip_all (b : Nat) (init : List Nat) :
    ∀ N n : Nat, Bu N (init ++ [b, 0]) n → Bu N (init ++ [b % 2 ^ 7]) n := by
  induction init with
  | nil =>
    intro N n h
    obtain ⟨h1, h2, h3, m, h4, h5⟩ := strip_inv h rfl (by simp)
    have hm : m = 0 := strip_zero h4 rfl
    have hp : 2 ^ 7 ≤ 2 ^ N := Nat.pow_le_pow_right (by decide) (by omega)
    have hn : n = b % 2 ^ 7 := by omega
    have hb : b % 2 ^ 7 < 2 ^ 7 := Nat.mod_lt _ (by decide)
    rw [hn]
    exact Bu.last hb (Nat.lt_of_lt_of_le hb hp)
  | cons c init ih =>
    intro N n h
    obtain ⟨h1, h2, h3, m, h4, h5⟩ := strip_inv h rfl (by simp)
    rw [h5]
    exact Bu.more h1 h2 h3 (ih _ _ h4)

theorem _root_.Statements.bu_strip_zero.solution : type_of% @Statements.bu_strip_zero := by
  intro N init b n h
  exact strip_all b init N n h
