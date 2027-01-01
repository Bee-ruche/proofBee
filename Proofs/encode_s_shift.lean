import Statements

/-- Enough fuel is enough: two amounts of fuel, each at least `i.natAbs`, give the same bytes. -/
theorem encodeSAux_fuel_irrel (f : Nat) : ∀ (g : Nat) (i : Int), i.natAbs ≤ f → i.natAbs ≤ g →
    Statements.encodeSAux f i = Statements.encodeSAux g i := by
  induction f with
  | zero =>
    intro g i hf hg
    have hi : i = 0 := by omega
    subst hi
    cases g with
    | zero => rfl
    | succ g => rfl
  | succ f ih =>
    intro g i hf hg
    cases g with
    | zero =>
      have hi : i = 0 := by omega
      subst hi
      rfl
    | succ g =>
      unfold Statements.encodeSAux
      split
      focus rfl
      rename_i h
      rw [ih g (i / 2 ^ 7) (by omega) (by omega)]

/-- One step of the encoder on a multiple of `2 ^ 7` other than 0. -/
theorem encodeS_mul_step (j : Int) (hj : j ≠ 0) :
    Statements.encodeS (2 ^ 7 * j) = 0x80 :: Statements.encodeS j := by
  have hq : (2 ^ 7 * j : Int) / 2 ^ 7 = j := by omega
  have hr : (2 ^ 7 * j : Int) % 2 ^ 7 = 0 := by omega
  unfold Statements.encodeS
  rw [encodeSAux_fuel_irrel (2 ^ 7 * j : Int).natAbs ((2 ^ 7 * j : Int).natAbs + 1) _ (by omega) (by omega)]
  rw [Statements.encodeSAux, if_neg (by omega), hq, hr]
  rw [encodeSAux_fuel_irrel (2 ^ 7 * j : Int).natAbs j.natAbs j (by omega) (by omega)]
  rfl

theorem _root_.Statements.encode_s_shift.solution : type_of% @Statements.encode_s_shift := by
  intro i k hi
  induction k with
  | zero => simp
  | succ k ih =>
    have hp : (2 ^ (7 * (k + 1)) * i : Int) = 2 ^ 7 * (2 ^ (7 * k) * i) := by
      rw [show 7 * (k + 1) = 7 + 7 * k by omega, Int.pow_add, Int.mul_assoc]
    have hn : (2 ^ (7 * k) * i : Int) ≠ 0 :=
      Int.mul_ne_zero (Int.pow_ne_zero (by decide)) hi
    rw [hp, encodeS_mul_step _ hn, ih, List.replicate_succ]
    rfl
