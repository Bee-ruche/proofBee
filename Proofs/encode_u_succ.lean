import Statements

/-- Any fuel of at least `n` gives the same encoding. -/
theorem encode_u_succ_fuel : ∀ (f g n : Nat), n ≤ f → n ≤ g →
    Statements.encodeUAux f n = Statements.encodeUAux g n := by
  intro f
  induction f with
  | zero =>
    intro g n hf _
    have hn : n = 0 := by omega
    subst hn
    cases g with
    | zero => rfl
    | succ g => simp [Statements.encodeUAux]
  | succ f ih =>
    intro g n hf hg
    cases g with
    | zero =>
      have hn : n = 0 := by omega
      subst hn
      simp [Statements.encodeUAux]
    | succ g =>
      by_cases h : n < 2 ^ 7
      · simp only [Statements.encodeUAux, if_pos h]
      · simp only [Statements.encodeUAux, if_neg h]
        rw [ih g (n / 2 ^ 7) (by omega) (by omega)]

theorem encode_u_succ_small (n : Nat) (h : n < 2 ^ 7) : Statements.encodeU n = [n] := by
  unfold Statements.encodeU
  cases n with
  | zero => rfl
  | succ m => simp only [Statements.encodeUAux, if_pos h]

theorem encode_u_succ_large (n : Nat) (h : ¬ n < 2 ^ 7) :
    Statements.encodeU n = (n % 2 ^ 7 + 2 ^ 7) :: Statements.encodeU (n / 2 ^ 7) := by
  unfold Statements.encodeU
  cases n with
  | zero => omega
  | succ m =>
    simp only [Statements.encodeUAux, if_neg h]
    rw [encode_u_succ_fuel m ((m + 1) / 2 ^ 7) ((m + 1) / 2 ^ 7) (by omega) (by omega)]

theorem _root_.Statements.encode_u_succ.solution : type_of% @Statements.encode_u_succ := by
  intro n h
  by_cases hn : n < 2 ^ 7
  · have hs : n + 1 < 2 ^ 7 := by omega
    exact ⟨n, [], encode_u_succ_small n hn, encode_u_succ_small (n + 1) hs⟩
  · have hs : ¬ n + 1 < 2 ^ 7 := by omega
    have hq : (n + 1) / 2 ^ 7 = n / 2 ^ 7 := by omega
    have hr : (n + 1) % 2 ^ 7 + 2 ^ 7 = n % 2 ^ 7 + 2 ^ 7 + 1 := by omega
    refine ⟨n % 2 ^ 7 + 2 ^ 7, Statements.encodeU (n / 2 ^ 7), encode_u_succ_large n hn, ?_⟩
    rw [encode_u_succ_large (n + 1) hs, hq, hr]
