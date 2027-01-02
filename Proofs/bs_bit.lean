import Statements

/-- The low seven bits of `128 * m + n` are those of `n`. -/
theorem bsBit_low (m : Int) (n t : Nat) (ht : t < 7) :
    (128 * m + (n : Int)) / 2 ^ t % 2 = 1 ↔ n.testBit t = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff]
  have h : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 := by omega
  rcases h with h | h | h | h | h | h | h <;> subst h <;> omega

theorem bsBit_shift (i : Int) (s : Nat) : i / 2 ^ (7 + s) = i / 128 / 2 ^ s := by
  rw [Int.pow_add, ← Int.ediv_ediv_of_nonneg (by decide)]
  rfl

theorem bsBit_neg_one (s : Nat) : (-1 : Int) / 2 ^ s = -1 := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [Int.pow_succ, ← Int.ediv_ediv_of_nonneg (Int.le_of_lt (Int.pow_pos (by decide))), ih]
    decide

theorem bsBit_ones : ∀ r, r < 7 → Nat.testBit 0x7F r = true := by decide

theorem _root_.Statements.bs_bit.solution : type_of% @Statements.bs_bit := by
  intro N bs i t h
  induction h generalizing t with
  | @pos N n h1 h2 =>
    have hs : ¬ ((n : Int) < 0) := by omega
    by_cases ht : t < 7
    · have h0 : t / 7 = 0 := by omega
      have h1 : t % 7 = t := by omega
      have e := bsBit_low 0 n t ht
      rw [show (128 * 0 + (n : Int)) = (n : Int) by omega] at e
      rw [h0, h1]
      exact e
    · obtain ⟨s, rfl⟩ : ∃ s, t = 7 + s := ⟨t - 7, by omega⟩
      have h0 : (7 + s) / 7 = s / 7 + 1 := by omega
      rw [bsBit_shift, show (n : Int) / 128 = 0 by omega, h0, if_neg hs]
      simp
  | @neg N n h1 h2 h3 =>
    have hs : (n : Int) - 2 ^ 7 < 0 := by omega
    by_cases ht : t < 7
    · have h0 : t / 7 = 0 := by omega
      have h1 : t % 7 = t := by omega
      have e := bsBit_low (-1) n t ht
      rw [show (128 * (-1) + (n : Int)) = (n : Int) - 2 ^ 7 by omega] at e
      rw [h0, h1]
      exact e
    · obtain ⟨s, rfl⟩ : ∃ s, t = 7 + s := ⟨t - 7, by omega⟩
      have h0 : (7 + s) / 7 = s / 7 + 1 := by omega
      have hb := bsBit_ones ((7 + s) % 7) (by omega)
      rw [bsBit_shift, show ((n : Int) - 2 ^ 7) / 128 = -1 by omega, bsBit_neg_one, h0, if_pos hs]
      exact ⟨fun _ => hb, fun _ => by decide⟩
  | @more N n bs i h1 h2 h3 _ ih =>
    by_cases ht : t < 7
    · have h0 : t / 7 = 0 := by omega
      have h1 : t % 7 = t := by omega
      have e := bsBit_low (i - 1) n t ht
      rw [show (128 * (i - 1) + (n : Int)) = 2 ^ 7 * i + ((n : Int) - 2 ^ 7) by omega] at e
      rw [h0, h1]
      exact e
    · obtain ⟨s, rfl⟩ : ∃ s, t = 7 + s := ⟨t - 7, by omega⟩
      have h0 : (7 + s) / 7 = s / 7 + 1 := by omega
      have h4 : (7 + s) % 7 = s % 7 := by omega
      have h5 : (2 ^ 7 * i + ((n : Int) - 2 ^ 7) < 0) = (i < 0) := propext (by omega)
      rw [bsBit_shift, show (2 ^ 7 * i + ((n : Int) - 2 ^ 7)) / 128 = i by omega, h0, h4]
      simp only [h5]
      exact ih s
