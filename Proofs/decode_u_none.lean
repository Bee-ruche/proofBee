import Statements

open Statements

/-- What the decoder reads is an encoding, followed by the rest it returns. -/
theorem decode_u_none_sound (bs : List Nat) : ∀ (N n : Nat) (rest : List Nat),
    decodeU N bs = some (n, rest) → Exists fun code => bs = code ++ rest ∧ Bu N code n := by
  induction bs with
  | nil =>
    intro N n rest h
    simp [decodeU] at h
  | cons b tail ih =>
    intro N n rest h
    unfold decodeU at h
    split at h
    all_goals rename_i hb
    focus
      split at h
      all_goals rename_i hN
      focus
        injection h with h
        injection h with h₁ h₂
        subst h₁
        subst h₂
        exact ⟨[b], rfl, Bu.last hb hN⟩
      focus
        contradiction
    focus
      split at h
      all_goals rename_i hc
      focus
        split at h
        focus
          rename_i m rest' hd
          injection h with h
          injection h with h₁ h₂
          subst h₁
          subst h₂
          obtain ⟨code, he, hu⟩ := ih (N - 7) m rest' hd
          subst he
          exact ⟨b :: code, rfl, Bu.more hc.left (Nat.le_of_not_lt hb) hc.right hu⟩
        focus
          contradiction
      focus
        contradiction

/-- An encoding, followed by anything, is read. -/
theorem decode_u_none_complete (N n : Nat) (code rest : List Nat) (h : Bu N code n) :
    decodeU N (code ++ rest) = some (n, rest) := by
  induction h with
  | last h₁ h₂ => simp only [List.cons_append, List.nil_append, decodeU, if_pos h₁, if_pos h₂]
  | more h₁ h₂ h₃ _ ih =>
    simp only [List.cons_append, decodeU, if_neg (Nat.not_lt_of_le h₂), if_pos (And.intro h₁ h₃), ih]

theorem _root_.Statements.decode_u_none.solution : type_of% @Statements.decode_u_none := by
  intro N bs
  constructor
  focus
    intro h code rest n he hu
    rw [he, decode_u_none_complete N n code rest hu] at h
    contradiction
  focus
    intro h
    generalize hd : decodeU N bs = r
    cases r with
    | none => rfl
    | some p =>
      obtain ⟨n, rest⟩ := p
      obtain ⟨code, he, hu⟩ := decode_u_none_sound bs N n rest hd
      exact absurd hu (h code rest n he)
