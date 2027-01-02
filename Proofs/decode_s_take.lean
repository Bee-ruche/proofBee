import Statements

/-- The last step of the signed decoder: the value a continuation byte gives depends on the rest's value alone. -/
theorem decode_s_take_step (n : Nat) (a b : Option (Int × List Nat)) (h : a.map Prod.fst = b.map Prod.fst) :
    (match a with
      | some (i, rest') => some (2 ^ 7 * i + ((n : Int) - 2 ^ 7), rest')
      | none => none).map Prod.fst =
    (match b with
      | some (i, rest') => some (2 ^ 7 * i + ((n : Int) - 2 ^ 7), rest')
      | none => none).map Prod.fst := by
  rcases a with _ | ⟨i, r⟩ <;> rcases b with _ | ⟨j, s⟩ <;> simp_all

theorem _root_.Statements.decode_s_take.solution : type_of% @Statements.decode_s_take := by
  intro N bs
  induction bs generalizing N with
  | nil => intro _; simp
  | cons n rest ih =>
    intro hN
    have hk : (N + 6) / 7 = (N - 1) / 7 + 1 := by omega
    rw [hk, List.take_succ_cons]
    unfold Statements.decodeS
    by_cases h6 : n < 2 ^ 6
    · rw [if_pos h6, if_pos h6]
      by_cases h : n < 2 ^ (N - 1)
      · rw [if_pos h, if_pos h]; rfl
      · rw [if_neg h, if_neg h]
    · rw [if_neg h6, if_neg h6]
      by_cases h7 : n < 2 ^ 7
      · rw [if_pos h7, if_pos h7]
        by_cases h : (n : Int) ≥ 2 ^ 7 - 2 ^ (N - 1)
        · rw [if_pos h, if_pos h]; rfl
        · rw [if_neg h, if_neg h]
      · rw [if_neg h7, if_neg h7]
        by_cases h8 : n < 2 ^ 8 ∧ N > 7
        · rw [if_pos h8, if_pos h8]
          have hN' : 0 < N - 7 := by omega
          have e : (N - 1) / 7 = (N - 7 + 6) / 7 := by omega
          rw [e]
          exact decode_s_take_step n _ _ (ih (N - 7) hN')
        · rw [if_neg h8, if_neg h8]
