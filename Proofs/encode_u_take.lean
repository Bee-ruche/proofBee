import Statements

/-- When the encoder's loop writes more than one byte, it writes the low seven bits with the high bit set, then goes on
with the other bits, and the fuel left is still enough for them. -/
theorem encodeUAux_of_long (k fuel n : Nat) (hn : n ≤ fuel) (h : k + 1 < (Statements.encodeUAux fuel n).length) :
    Exists fun fuel' => n / 2 ^ 7 ≤ fuel' ∧
      Statements.encodeUAux fuel n = (n % 2 ^ 7 + 2 ^ 7) :: Statements.encodeUAux fuel' (n / 2 ^ 7) := by
  cases fuel with
  | zero =>
    simp only [Statements.encodeUAux, List.length_cons, List.length_nil] at h
    omega
  | succ fuel =>
    rcases Nat.lt_or_ge n (2 ^ 7) with hlt | hge
    · simp only [Statements.encodeUAux, if_pos hlt, List.length_cons, List.length_nil] at h
      omega
    · refine ⟨fuel, by omega, ?_⟩
      simp only [Statements.encodeUAux, if_neg (Nat.not_lt.mpr hge)]

/-- The statement for the encoder's loop, with any fuels that are enough. -/
theorem encodeUAux_take (k : Nat) : ∀ f g a b : Nat, a ≤ f → b ≤ g →
    k < (Statements.encodeUAux f a).length → k < (Statements.encodeUAux g b).length →
    ((Statements.encodeUAux f a).take k = (Statements.encodeUAux g b).take k ↔
      a % 2 ^ (7 * k) = b % 2 ^ (7 * k)) := by
  induction k with
  | zero =>
    intro f g a b _ _ _ _
    simp only [List.take_zero, Nat.mul_zero, Nat.pow_zero, Nat.mod_one]
  | succ k ih =>
    intro f g a b hf hg ha hb
    obtain ⟨f', hf', ea⟩ := encodeUAux_of_long k f a hf ha
    obtain ⟨g', hg', eb⟩ := encodeUAux_of_long k g b hg hb
    rw [ea, List.length_cons] at ha
    rw [eb, List.length_cons] at hb
    have hk := ih f' g' (a / 2 ^ 7) (b / 2 ^ 7) hf' hg' (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb)
    have hp : 2 ^ (7 * (k + 1)) = 2 ^ 7 * 2 ^ (7 * k) := by
      rw [← Nat.pow_add, Nat.mul_succ, Nat.add_comm]
    rw [ea, eb, List.take_succ_cons, List.take_succ_cons, List.cons.injEq, hk, hp, Nat.mod_mul, Nat.mod_mul]
    constructor
    · intro ⟨h1, h2⟩
      rw [Nat.add_right_cancel h1, h2]
    · intro h
      constructor <;> omega

theorem _root_.Statements.encode_u_take.solution : type_of% @Statements.encode_u_take := by
  intro a b k ha hb
  exact encodeUAux_take k a b a b (Nat.le_refl a) (Nat.le_refl b) ha hb
