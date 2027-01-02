import Statements

/-- Any two fuels of at least `i.natAbs` give the same list. -/
theorem encodeSAux_fuel (f : Nat) : ∀ (g : Nat) (i : Int), i.natAbs ≤ f → i.natAbs ≤ g →
    Statements.encodeSAux f i = Statements.encodeSAux g i := by
  induction f with
  | zero =>
    intro g i hf hg
    have hi : -2 ^ 6 ≤ i ∧ i < 2 ^ 6 := by omega
    cases g with
    | zero => rfl
    | succ g => simp only [Statements.encodeSAux, if_pos hi]
  | succ f ih =>
    intro g i hf hg
    by_cases hi : -2 ^ 6 ≤ i ∧ i < 2 ^ 6
    · cases g with
      | zero => simp only [Statements.encodeSAux, if_pos hi]
      | succ g => simp only [Statements.encodeSAux, if_pos hi]
    · cases g with
      | zero => omega
      | succ g =>
        simp only [Statements.encodeSAux, if_neg hi]
        rw [ih g (i / 2 ^ 7) (by omega) (by omega)]

/-- One step of the encoder on a value that does not fit the last byte. -/
theorem encodeS_step (i : Int) (h : i < -2 ^ 6 ∨ 2 ^ 6 ≤ i) :
    Statements.encodeS i = ((i % 2 ^ 7).toNat + 2 ^ 7) :: Statements.encodeS (i / 2 ^ 7) := by
  have hi : ¬(-2 ^ 6 ≤ i ∧ i < 2 ^ 6) := by omega
  unfold Statements.encodeS
  generalize hk : i.natAbs = k
  cases k with
  | zero => omega
  | succ k =>
    simp only [Statements.encodeSAux, if_neg hi]
    rw [encodeSAux_fuel k (i / 2 ^ 7).natAbs (i / 2 ^ 7) (by omega) (Nat.le_refl _)]

theorem _root_.Statements.encode_s_concat.solution : type_of% @Statements.encode_s_concat := by
  intro a k i ha hi
  induction k generalizing a with
  | zero =>
    have h0 : a = 0 := by
      have h1 : a < 1 := ha
      omega
    subst h0
    simp
  | succ k ih =>
    have hn : 2 ^ (7 * (k + 1)) = 2 ^ 7 * 2 ^ (7 * k) := by
      rw [show 7 * (k + 1) = 7 + 7 * k by omega, Nat.pow_add]
    have hz : (2 ^ (7 * (k + 1)) * i : Int) = 2 ^ 7 * (2 ^ (7 * k) * i) := by
      rw [show 7 * (k + 1) = 7 + 7 * k by omega, Int.pow_add, Int.mul_assoc]
    rw [hn] at ha
    have ih' := ih (a / 2 ^ 7) (by omega)
    have hc : ((2 ^ (7 * k) : Nat) : Int) = 2 ^ (7 * k) := by simp
    have hpos : 0 < 2 ^ (7 * k) := Nat.pow_pos (by decide)
    -- The product is at least the power, or at most minus twice the power.
    have hb : ((2 ^ (7 * k) : Nat) : Int) ≤ 2 ^ (7 * k) * i ∨
        2 ^ (7 * k) * i ≤ -2 * ((2 ^ (7 * k) : Nat) : Int) := by
      rw [← hc]
      cases hi with
      | inl h =>
        right
        have h2 := Int.mul_le_mul_of_nonneg_left (show i ≤ -2 by omega)
          (Int.natCast_nonneg (2 ^ (7 * k)))
        omega
      | inr h =>
        left
        have h2 := Int.mul_le_mul_of_nonneg_left (show 1 ≤ i by omega)
          (Int.natCast_nonneg (2 ^ (7 * k)))
        omega
    rw [hz]
    generalize (2 ^ (7 * k) * i : Int) = m at *
    generalize 2 ^ (7 * k) = p at *
    have hq : ((a : Int) + 2 ^ 7 * m) / 2 ^ 7 = ((a / 2 ^ 7 : Nat) : Int) + m := by omega
    have hr : (((a : Int) + 2 ^ 7 * m) % 2 ^ 7).toNat = a % 2 ^ 7 := by omega
    rw [encodeS_step _ (by omega), hq, hr, ih', List.range_succ_eq_map, List.map_cons, List.map_map,
      List.cons_append]
    congr 1
    · simp
    · congr 1
      apply List.map_congr_left
      intro j _
      show a / 2 ^ 7 / 2 ^ (7 * j) % 2 ^ 7 + 2 ^ 7 = a / 2 ^ (7 * (j + 1)) % 2 ^ 7 + 2 ^ 7
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, show 7 + 7 * j = 7 * (j + 1) by omega]
