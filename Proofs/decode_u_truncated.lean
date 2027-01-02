import Statements

theorem decodeU_take_none {N : Nat} {bs : List Nat} {n : Nat} (h : Statements.Bu N bs n) :
    ∀ (M k : Nat), k < bs.length → Statements.decodeU M (bs.take k) = none := by
  induction h with
  | last h₁ h₂ =>
    intro M k hk
    have hk0 : k = 0 := by
      simp only [List.length_cons, List.length_nil] at hk
      omega
    subst hk0
    simp only [List.take_zero, Statements.decodeU]
  | more h₁ h₂ h₃ h₄ ih =>
    intro M k hk
    cases k with
    | zero => simp only [List.take_zero, Statements.decodeU]
    | succ k =>
      simp only [List.length_cons] at hk
      have hrec := ih (M - 7) k (by omega)
      simp only [List.take_succ_cons, Statements.decodeU, hrec]
      rw [if_neg (by omega)]
      split <;> rfl

theorem _root_.Statements.decode_u_truncated.solution : type_of% @Statements.decode_u_truncated := by
  intro N M bs n k h hk
  exact decodeU_take_none h M k hk
