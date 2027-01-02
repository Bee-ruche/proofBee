import Statements

theorem decodeS_take_none (N : Nat) (bs : List Nat) (i : Int) (h : Statements.Bs N bs i) :
    ∀ M k : Nat, k < bs.length → Statements.decodeS M (bs.take k) = none := by
  induction h with
  | pos _ _ =>
    intro M k hk
    have h0 : k = 0 := by simp at hk; omega
    subst h0
    simp [Statements.decodeS]
  | neg _ _ _ =>
    intro M k hk
    have h0 : k = 0 := by simp at hk; omega
    subst h0
    simp [Statements.decodeS]
  | more h₁ h₂ _ _ ih =>
    intro M k hk
    cases k with
    | zero => simp [Statements.decodeS]
    | succ k =>
      have hk' := ih (M - 7) k (by simp at hk; omega)
      rw [List.take_succ_cons, Statements.decodeS, if_neg (by omega), if_neg (by omega), hk']
      split <;> rfl

theorem _root_.Statements.decode_s_truncated.solution : type_of% @Statements.decode_s_truncated := by
  intros
  apply decodeS_take_none <;> assumption
