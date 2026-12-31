import Statements

theorem _root_.Statements.inv_signed_injective.solution : type_of% @Statements.inv_signed_injective := by
  intro N i j hN hi₁ hi₂ hj₁ hj₂ h
  have hp : (2 : Int) ^ N = 2 ^ (N - 1) * 2 := by
    have e : (2 : Int) ^ (N - 1 + 1) = 2 ^ (N - 1) * 2 := Int.pow_succ 2 (N - 1)
    rw [Nat.sub_add_cancel hN] at e
    exact e
  unfold Statements.invSigned at h
  rw [hp] at h
  generalize (2 : Int) ^ (N - 1) = p at hi₁ hi₂ hj₁ hj₂ h
  split at h <;> split at h <;> omega
