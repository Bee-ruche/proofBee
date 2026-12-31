import Statements

namespace EncodeUValid
open Statements

/-- The encoder's loop is valid with any fuel of at least the value. -/
theorem aux (fuel : Nat) : ∀ N n : Nat, n ≤ fuel → n < 2 ^ N → Bu N (encodeUAux fuel n) n := by
  induction fuel with
  | zero =>
    intro N n hf hn
    have h0 : n < 2 ^ 7 := by omega
    exact Bu.last h0 hn
  | succ fuel ih =>
    intro N n hf hn
    unfold encodeUAux
    split
    · next h => exact Bu.last h hn
    · next h =>
      have hN : N > 7 := by
        apply Nat.lt_of_not_le
        intro hle
        have hp : 2 ^ N ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) hle
        omega
      have hpow : 2 ^ N = 2 ^ (N - 7) * 2 ^ 7 := by
        rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hN)]
      have hq : n / 2 ^ 7 < 2 ^ (N - 7) := by
        apply Nat.div_lt_of_lt_mul
        rw [Nat.mul_comm, ← hpow]
        exact hn
      have hb := Bu.more (N := N) (n := n % 2 ^ 7 + 2 ^ 7) (by omega) (by omega) hN
        (ih (N - 7) (n / 2 ^ 7) (by omega) hq)
      have hv : 2 ^ 7 * (n / 2 ^ 7) + (n % 2 ^ 7 + 2 ^ 7 - 2 ^ 7) = n := by omega
      rw [hv] at hb
      exact hb

end EncodeUValid

theorem _root_.Statements.encode_u_valid.solution : type_of% @Statements.encode_u_valid := by
  intro N n h
  exact EncodeUValid.aux n N n (Nat.le_refl n) h
