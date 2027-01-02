import Statements

theorem _root_.Statements.bu_bit.solution : type_of% @Statements.bu_bit := by
  intro N bs n t h
  induction h generalizing t with
  | @last N n h7 _ =>
    by_cases ht : t < 7
    · have h1 : t / 7 = 0 := by omega
      have h2 : t % 7 = t := by omega
      rw [h1, h2, List.getD_cons_zero]
    · obtain ⟨s, rfl⟩ : ∃ s, t = 7 + s := ⟨t - 7, by omega⟩
      have h1 : (7 + s) / 7 = s / 7 + 1 := by omega
      have hp : 2 ^ 7 ≤ 2 ^ (7 + s) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [h1, List.getD_cons_succ, List.getD_nil, Nat.zero_testBit]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h7 hp)
  | @more N b m bs h8 h7 _ _ ih =>
    by_cases ht : t < 7
    · have h1 : t / 7 = 0 := by omega
      have h2 : t % 7 = t := by omega
      rw [h1, h2, List.getD_cons_zero, Nat.testBit_eq_decide_div_mod_eq,
        Nat.testBit_eq_decide_div_mod_eq]
      have hc : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 := by omega
      have he : (2 ^ 7 * m + (b - 2 ^ 7)) / 2 ^ t % 2 = b / 2 ^ t % 2 := by
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      rw [he]
    · obtain ⟨s, rfl⟩ : ∃ s, t = 7 + s := ⟨t - 7, by omega⟩
      have h1 : (7 + s) / 7 = s / 7 + 1 := by omega
      have h2 : (7 + s) % 7 = s % 7 := by omega
      have hq : (2 ^ 7 * m + (b - 2 ^ 7)) / 2 ^ 7 = m := by omega
      rw [h1, h2, List.getD_cons_succ, ← ih s, Nat.testBit_eq_decide_div_mod_eq,
        Nat.testBit_eq_decide_div_mod_eq, Nat.pow_add, ← Nat.div_div_eq_div_mul, hq]
