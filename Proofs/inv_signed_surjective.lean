import Statements

/-- `n` itself when it is below `2 ^ (N - 1)`, `n - 2 ^ N` otherwise. -/
theorem _root_.Statements.inv_signed_surjective.solution : type_of% @Statements.inv_signed_surjective := by
  intro N n hN hn
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hc : ((2 ^ M : Nat) : Int) = (2 : Int) ^ M := by simp
  have hs : (2 : Int) ^ (M + 1) = 2 ^ M * 2 := Int.pow_succ 2 M
  have hn' : n < 2 ^ M * 2 := by rw [← Nat.pow_succ]; exact hn
  rw [Nat.add_sub_cancel]
  by_cases h : n < 2 ^ M
  · refine ⟨(n : Int), by omega, by omega, ?_⟩
    unfold Statements.invSigned
    rw [if_pos (by omega)]
    omega
  · refine ⟨(n : Int) - 2 ^ (M + 1), by omega, by omega, ?_⟩
    unfold Statements.invSigned
    rw [if_neg (by omega)]
    omega
