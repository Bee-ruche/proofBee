import Statements

/-- The low seven bits of `128 * m + n` are those of `n`. -/
theorem biBit_low (m : Int) (n t : Nat) (ht : t < 7) :
    (128 * m + (n : Int)) / 2 ^ t % 2 = 1 ↔ n.testBit t = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff]
  have h : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 := by omega
  rcases h with h | h | h | h | h | h | h <;> subst h <;> omega

theorem biBit_shift (i : Int) (s : Nat) : i / 2 ^ (7 + s) = i / 128 / 2 ^ s := by
  rw [Int.pow_add, ← Int.ediv_ediv_of_nonneg (by decide)]
  rfl

theorem biBit_neg_one (s : Nat) : (-1 : Int) / 2 ^ s = -1 := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [Int.pow_succ, ← Int.ediv_ediv_of_nonneg (Int.le_of_lt (Int.pow_pos (by decide))), ih]
    decide

theorem biBit_ones : ∀ r, r < 7 → Nat.testBit 0x7F r = true := by decide

/-- Bit `t` of a signed value, in two's complement, read on the bytes of any of its encodings. -/
theorem biBit_signed (N : Nat) (bs : List Nat) (i : Int) (t : Nat) (h : Statements.Bs N bs i) :
    i / 2 ^ t % 2 = 1 ↔ (bs.getD (t / 7) (if i < 0 then 0x7F else 0x00)).testBit (t % 7) = true := by
  induction h generalizing t with
  | @pos N n h1 h2 =>
    have hs : ¬ ((n : Int) < 0) := by omega
    by_cases ht : t < 7
    · have h0 : t / 7 = 0 := by omega
      have h1 : t % 7 = t := by omega
      have e := biBit_low 0 n t ht
      rw [show (128 * 0 + (n : Int)) = (n : Int) by omega] at e
      rw [h0, h1]
      exact e
    · obtain ⟨s, rfl⟩ : ∃ s, t = 7 + s := ⟨t - 7, by omega⟩
      have h0 : (7 + s) / 7 = s / 7 + 1 := by omega
      rw [biBit_shift, show (n : Int) / 128 = 0 by omega, h0, if_neg hs]
      simp
  | @neg N n h1 h2 h3 =>
    have hs : (n : Int) - 2 ^ 7 < 0 := by omega
    by_cases ht : t < 7
    · have h0 : t / 7 = 0 := by omega
      have h1 : t % 7 = t := by omega
      have e := biBit_low (-1) n t ht
      rw [show (128 * (-1) + (n : Int)) = (n : Int) - 2 ^ 7 by omega] at e
      rw [h0, h1]
      exact e
    · obtain ⟨s, rfl⟩ : ∃ s, t = 7 + s := ⟨t - 7, by omega⟩
      have h0 : (7 + s) / 7 = s / 7 + 1 := by omega
      have hb := biBit_ones ((7 + s) % 7) (by omega)
      rw [biBit_shift, show ((n : Int) - 2 ^ 7) / 128 = -1 by omega, biBit_neg_one, h0, if_pos hs]
      exact ⟨fun _ => hb, fun _ => by decide⟩
  | @more N n bs i h1 h2 h3 _ ih =>
    by_cases ht : t < 7
    · have h0 : t / 7 = 0 := by omega
      have h1 : t % 7 = t := by omega
      have e := biBit_low (i - 1) n t ht
      rw [show (128 * (i - 1) + (n : Int)) = 2 ^ 7 * i + ((n : Int) - 2 ^ 7) by omega] at e
      rw [h0, h1]
      exact e
    · obtain ⟨s, rfl⟩ : ∃ s, t = 7 + s := ⟨t - 7, by omega⟩
      have h0 : (7 + s) / 7 = s / 7 + 1 := by omega
      have h4 : (7 + s) % 7 = s % 7 := by omega
      have h5 : (2 ^ 7 * i + ((n : Int) - 2 ^ 7) < 0) = (i < 0) := propext (by omega)
      rw [biBit_shift, show (2 ^ 7 * i + ((n : Int) - 2 ^ 7)) / 128 = i by omega, h0, h4]
      simp only [h5]
      exact ih s

/-- The powers of two of the naturals, seen in the integers. -/
theorem biBit_cast_pow (k : Nat) : ((2 ^ k : Nat) : Int) = (2 : Int) ^ k := by
  exact Int.natCast_pow 2 k

/-- A signed encoding at a width `N` gives a value of the range of `sN(N)`. -/
theorem biBit_range (N : Nat) (bs : List Nat) (i : Int) (h : Statements.Bs N bs i) :
    -(2 : Int) ^ (N - 1) ≤ i ∧ i < (2 : Int) ^ (N - 1) := by
  induction h with
  | @pos N n h1 h2 =>
    have e := biBit_cast_pow (N - 1)
    generalize (2 : Int) ^ (N - 1) = p at *
    generalize (2 : Nat) ^ (N - 1) = q at *
    omega
  | @neg N n h1 h2 h3 =>
    have e := biBit_cast_pow (N - 1)
    have q0 : 0 < (2 : Nat) ^ (N - 1) := Nat.two_pow_pos (N - 1)
    generalize (2 : Int) ^ (N - 1) = p at *
    generalize (2 : Nat) ^ (N - 1) = q at *
    omega
  | @more N n bs i h1 h2 h3 h4 ih =>
    have e : (2 : Int) ^ (N - 1) = 2 ^ 7 * 2 ^ (N - 7 - 1) := by
      rw [← Int.pow_add]
      have : N - 1 = 7 + (N - 7 - 1) := by omega
      rw [← this]
    rw [e]
    generalize (2 : Int) ^ (N - 7 - 1) = p at *
    omega

/-- The bit `t` of a natural number, read on the integer it is. -/
theorem biBit_cast (n t : Nat) : n.testBit t = true ↔ (n : Int) / 2 ^ t % 2 = 1 := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff, ← biBit_cast_pow, ← Int.natCast_ediv]
  omega

/-- Adding `2 ^ N` leaves the bits below `N` as they are. -/
theorem biBit_add_pow (i : Int) (N t : Nat) (ht : t < N) :
    (i + 2 ^ N) / 2 ^ t % 2 = i / 2 ^ t % 2 := by
  have e : (2 : Int) ^ N = 2 ^ t * (2 ^ (N - t - 1) * 2) := by
    rw [← Int.pow_succ, ← Int.pow_add]
    have : N = t + (N - t - 1 + 1) := by omega
    rw [← this]
  have p : (2 : Int) ^ t ≠ 0 := Int.ne_of_gt (Int.pow_pos (by decide))
  rw [e, Int.add_mul_ediv_left _ _ p, Int.add_mul_emod_self_right]

theorem _root_.Statements.bi_bit.solution : type_of% @Statements.bi_bit := by
  intro N bs n t h ht
  rcases h with ⟨i, hb, hn⟩
  have r := biBit_range N bs i hb
  have s := biBit_signed N bs i t hb
  have c := biBit_cast_pow (N - 1)
  have d : (2 : Int) ^ N = 2 ^ (N - 1) * 2 := by
    rw [← Int.pow_succ]
    exact congrArg (fun k => (2 : Int) ^ k) (show N = N - 1 + 1 by omega)
  apply Bool.eq_iff_iff.mpr
  rw [biBit_cast]
  unfold Statements.invSigned at hn
  by_cases hi : 0 ≤ i
  · rw [if_pos hi] at hn
    have v : (n : Int) = i := by omega
    have l : n < 2 ^ (N - 1) := by omega
    rw [if_neg (by omega)] at s
    rw [v, if_pos l]
    exact s
  · rw [if_neg hi] at hn
    have v : (n : Int) = i + 2 ^ N := by omega
    have l : ¬ n < 2 ^ (N - 1) := by omega
    rw [if_pos (by omega)] at s
    rw [v, if_neg l, biBit_add_pow i N t ht]
    exact s
