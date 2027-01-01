import Statements

/-- The encoder's output does not depend on its fuel, once the fuel is at least the value. -/
theorem encodeUAux_fuel_drop (f : Nat) : ∀ (g n : Nat), n ≤ f → n ≤ g →
    Statements.encodeUAux f n = Statements.encodeUAux g n := by
  induction f with
  | zero =>
    intro g n hf hg
    have hn : n = 0 := by omega
    subst hn
    cases g with
    | zero => rfl
    | succ g => rfl
  | succ f ih =>
    intro g n hf hg
    cases g with
    | zero =>
      have hn : n = 0 := by omega
      subst hn
      rfl
    | succ g =>
      unfold Statements.encodeUAux
      by_cases hs : n < 2 ^ 7
      · rw [if_pos hs, if_pos hs]
      · rw [if_neg hs, if_neg hs, ih g (n / 2 ^ 7) (by omega) (by omega)]

theorem encodeU_small_drop (n : Nat) (hs : n < 2 ^ 7) : Statements.encodeU n = [n] := by
  unfold Statements.encodeU
  cases n with
  | zero => rfl
  | succ m =>
    unfold Statements.encodeUAux
    rw [if_pos hs]

theorem encodeU_large_drop (n : Nat) (hs : ¬ n < 2 ^ 7) :
    Statements.encodeU n = (n % 2 ^ 7 + 2 ^ 7) :: Statements.encodeU (n / 2 ^ 7) := by
  unfold Statements.encodeU
  cases n with
  | zero => omega
  | succ m =>
    rw [Statements.encodeUAux, if_neg hs,
      encodeUAux_fuel_drop m ((m + 1) / 2 ^ 7) ((m + 1) / 2 ^ 7) (by omega) (Nat.le_refl _)]

theorem encodeU_drop_all (k : Nat) : ∀ n : Nat, k < (Statements.encodeU n).length →
    (Statements.encodeU n).drop k = Statements.encodeU (n / 2 ^ (7 * k)) := by
  induction k with
  | zero =>
    intro n _
    rw [List.drop_zero, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  | succ k ih =>
    intro n h
    by_cases hs : n < 2 ^ 7
    · rw [encodeU_small_drop n hs, List.length_singleton] at h
      omega
    · rw [encodeU_large_drop n hs, List.length_cons] at h
      rw [encodeU_large_drop n hs, List.drop_succ_cons, ih (n / 2 ^ 7) (by omega),
        Nat.div_div_eq_div_mul, ← Nat.pow_add, show 7 + 7 * k = 7 * (k + 1) by omega]

theorem _root_.Statements.encode_u_drop.solution : type_of% @Statements.encode_u_drop := by
  intro n k h
  exact encodeU_drop_all k n h
