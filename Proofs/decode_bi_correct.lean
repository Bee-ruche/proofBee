import Statements

open Statements

/-- What `decodeS` reads is a `Bs` at the front of its input. -/
theorem decodeS_sound (bs : List Nat) : ∀ (N : Nat) (i : Int) (rest : List Nat),
    decodeS N bs = some (i, rest) → ∃ code, bs = code ++ rest ∧ Bs N code i := by
  induction bs with
  | nil => intro N i rest h; simp [decodeS] at h
  | cons n tl ih =>
    intro N i rest h
    unfold decodeS at h
    split at h
    · next h6 =>
      split at h
      · next hN =>
        cases h
        exact ⟨[n], rfl, Bs.pos h6 hN⟩
      · cases h
    · next h6 =>
      split at h
      · next h7 =>
        split at h
        · next hN =>
          cases h
          exact ⟨[n], rfl, Bs.neg (Nat.le_of_not_lt h6) h7 hN⟩
        · cases h
      · next h7 =>
        split at h
        · next h8 =>
          split at h
          · next j rest' hd =>
            cases h
            obtain ⟨code, hc, hb⟩ := ih (N - 7) j rest hd
            exact ⟨n :: code, by rw [hc]; rfl, Bs.more h8.1 (Nat.le_of_not_lt h7) h8.2 hb⟩
          · cases h
        · cases h

/-- `decodeS` reads back an encoding, and leaves what follows it. -/
theorem decodeS_complete {N : Nat} {code : List Nat} {i : Int} (rest : List Nat) (h : Bs N code i) :
    decodeS N (code ++ rest) = some (i, rest) := by
  induction h with
  | pos h6 hN =>
    rw [List.cons_append, List.nil_append, decodeS, if_pos h6, if_pos hN]
  | neg h6 h7 hN =>
    rw [List.cons_append, List.nil_append, decodeS, if_neg (Nat.not_lt_of_le h6), if_pos h7, if_pos hN]
  | more h8 h7 hN _ ih =>
    rw [List.cons_append, decodeS, if_neg (by omega), if_neg (by omega), if_pos ⟨h8, hN⟩, ih]

theorem _root_.Statements.decode_bi_correct.solution : type_of% @Statements.decode_bi_correct := by
  intro N bs rest n
  constructor
  · rintro ⟨i, hd, hn⟩
    obtain ⟨code, hc, hb⟩ := decodeS_sound bs N i rest hd
    exact ⟨code, hc, i, hb, hn⟩
  · rintro ⟨code, hc, i, hb, hn⟩
    exact ⟨i, by rw [hc]; exact decodeS_complete rest hb, hn⟩
