import Statements

/-- When the encoder's loop writes more than one byte, it writes the low seven bits with the high bit set, then goes on
with the other bits. -/
theorem encodeSAux_of_long (k fuel : Nat) (i : Int) (h : k + 1 < (Statements.encodeSAux fuel i).length) :
    ∃ fuel', Statements.encodeSAux fuel i =
      ((i % 2 ^ 7).toNat + 2 ^ 7) :: Statements.encodeSAux fuel' (i / 2 ^ 7) := by
  cases fuel with
  | zero =>
    simp only [Statements.encodeSAux, List.length_cons, List.length_nil] at h
    omega
  | succ fuel =>
    by_cases hi : -2 ^ 6 ≤ i ∧ i < 2 ^ 6
    · simp only [Statements.encodeSAux, if_pos hi, List.length_cons, List.length_nil] at h
      omega
    · exact ⟨fuel, by simp only [Statements.encodeSAux, if_neg hi]⟩

/-- The remainder by `2 ^ 7 * m`: the low seven bits, then the remainder by `m` of the other bits. -/
theorem emod_step (i m : Int) (hm : 0 < m) : i % (2 ^ 7 * m) = i % 2 ^ 7 + 2 ^ 7 * (i / 2 ^ 7 % m) := by
  have h0 := Int.emod_nonneg (i / 2 ^ 7) (Int.ne_of_gt hm)
  have h1 := Int.emod_lt_of_pos (i / 2 ^ 7) hm
  have h2 := Int.emod_add_mul_ediv (i / 2 ^ 7) m
  have h3 : i = (i % 2 ^ 7 + 2 ^ 7 * (i / 2 ^ 7 % m)) + 2 ^ 7 * m * (i / 2 ^ 7 / m) := by
    rw [Int.mul_assoc]
    omega
  have h4 : (i % 2 ^ 7 + 2 ^ 7 * (i / 2 ^ 7 % m)) % (2 ^ 7 * m) = i % 2 ^ 7 + 2 ^ 7 * (i / 2 ^ 7 % m) :=
    Int.emod_eq_of_lt (by omega) (by omega)
  calc i % (2 ^ 7 * m)
      = ((i % 2 ^ 7 + 2 ^ 7 * (i / 2 ^ 7 % m)) + 2 ^ 7 * m * (i / 2 ^ 7 / m)) % (2 ^ 7 * m) :=
        congrArg (· % (2 ^ 7 * m)) h3
    _ = (i % 2 ^ 7 + 2 ^ 7 * (i / 2 ^ 7 % m)) % (2 ^ 7 * m) := Int.add_mul_emod_self_left _ _ _
    _ = _ := h4

/-- The statement for the encoder's loop; it holds whatever the fuels. -/
theorem encodeSAux_take (k : Nat) : ∀ (f g : Nat) (i j : Int),
    k < (Statements.encodeSAux f i).length → k < (Statements.encodeSAux g j).length →
    ((Statements.encodeSAux f i).take k = (Statements.encodeSAux g j).take k ↔
      i % 2 ^ (7 * k) = j % 2 ^ (7 * k)) := by
  induction k with
  | zero =>
    intro f g i j _ _
    simp only [List.take_zero, Nat.mul_zero, Int.pow_zero, Int.emod_one]
  | succ k ih =>
    intro f g i j hi hj
    obtain ⟨f', ei⟩ := encodeSAux_of_long k f i hi
    obtain ⟨g', ej⟩ := encodeSAux_of_long k g j hj
    rw [ei, List.length_cons] at hi
    rw [ej, List.length_cons] at hj
    have hk := ih f' g' (i / 2 ^ 7) (j / 2 ^ 7) (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
    have hp : (2 : Int) ^ (7 * (k + 1)) = 2 ^ 7 * 2 ^ (7 * k) := by
      rw [← Int.pow_add, Nat.mul_succ, Nat.add_comm]
    have hm : (0 : Int) < 2 ^ (7 * k) := Int.pow_pos (by decide)
    rw [ei, ej, List.take_succ_cons, List.take_succ_cons, List.cons.injEq, hk, hp, emod_step i _ hm, emod_step j _ hm]
    constructor
    · intro ⟨h1, h2⟩
      rw [h2]
      omega
    · intro h
      constructor <;> omega

theorem _root_.Statements.encode_s_take.solution : type_of% @Statements.encode_s_take := by
  intro i j k hi hj
  exact encodeSAux_take k i.natAbs j.natAbs i j hi hj
