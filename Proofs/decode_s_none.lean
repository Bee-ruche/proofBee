import Statements

open Statements in
/-- An encoding followed by anything is read, and what follows it is left. -/
theorem decodeS_reads_encoding {N : Nat} {code : List Nat} {i : Int} (h : Bs N code i) (rest : List Nat) :
    decodeS N (code ++ rest) = some (i, rest) := by
  induction h with
  | pos h₁ h₂ => simp only [List.cons_append, List.nil_append, decodeS, if_pos h₁, if_pos h₂]
  | neg h₁ h₂ h₃ =>
    simp only [List.cons_append, List.nil_append, decodeS, if_neg (Nat.not_lt.mpr h₁), if_pos h₂, if_pos h₃]
  | @more N n bs i h₁ h₂ h₃ _ ih =>
    have h₄ : ¬ n < 2 ^ 6 := by omega
    have h₅ : ¬ n < 2 ^ 7 := by omega
    simp only [List.cons_append, decodeS, if_neg h₄, if_neg h₅, if_pos (And.intro h₁ h₃), ih]

open Statements in
/-- What the decoder reads is an encoding, at the head of its input. -/
theorem decodeS_reads_only_encodings (bs : List Nat) : ∀ (N : Nat) (i : Int) (rest : List Nat),
    decodeS N bs = some (i, rest) → ∃ code, bs = code ++ rest ∧ Bs N code i := by
  induction bs with
  | nil => intro N i rest h; simp [decodeS] at h
  | cons n tl ih =>
    intro N i rest h
    unfold decodeS at h
    split at h
    · next h₁ =>
      split at h
      · next h₂ =>
        cases h
        exact ⟨[n], rfl, Bs.pos h₁ h₂⟩
      · cases h
    · next h₁ =>
      split at h
      · next h₂ =>
        split at h
        · next h₃ =>
          cases h
          exact ⟨[n], rfl, Bs.neg (Nat.not_lt.mp h₁) h₂ h₃⟩
        · cases h
      · next h₂ =>
        split at h
        · next h₃ =>
          split at h
          · next j r hd =>
            cases h
            obtain ⟨code, hc, hb⟩ := ih _ _ _ hd
            exact ⟨n :: code, by rw [hc]; rfl, Bs.more h₃.1 (Nat.not_lt.mp h₂) h₃.2 hb⟩
          · cases h
        · cases h

theorem _root_.Statements.decode_s_none.solution : type_of% @Statements.decode_s_none := by
  intro N bs
  constructor
  · intro h code rest i hs hb
    rw [hs, decodeS_reads_encoding hb rest] at h
    cases h
  · intro h
    cases hd : Statements.decodeS N bs with
    | none => rfl
    | some p =>
      obtain ⟨i, rest⟩ := p
      obtain ⟨code, hs, hb⟩ := decodeS_reads_only_encodings bs N i rest hd
      exact absurd hb (h code rest i hs)
