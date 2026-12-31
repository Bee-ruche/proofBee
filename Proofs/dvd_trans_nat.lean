import Statements

theorem _root_.Statements.dvd_trans_nat.solution : type_of% @Statements.dvd_trans_nat := by
  intro a b c h₁ h₂
  obtain ⟨k, hk⟩ := h₁
  obtain ⟨m, hm⟩ := h₂
  exact ⟨k * m, by rw [hm, hk, Nat.mul_assoc]⟩
