import Statements

/-- What the decoder reads is an encoding, by induction on the bytes. -/
theorem decode_u_sound (bs : List Nat) : ∀ (N n : Nat) (rest : List Nat),
    Statements.decodeU N bs = some (n, rest) →
      Exists fun code => bs = code ++ rest ∧ Statements.Bu N code n := by
  induction bs with
  | nil =>
    intro N n rest h
    simp [Statements.decodeU] at h
  | cons b tl ih =>
    intro N n rest h
    unfold Statements.decodeU at h
    rcases Nat.lt_or_ge b (2 ^ 7) with h7 | h7
    rw [if_pos h7] at h
    rcases Nat.lt_or_ge b (2 ^ N) with hN | hN
    rw [if_pos hN] at h
    injection h with h
    injection h with h1 h2
    subst h1
    subst h2
    exact ⟨[b], rfl, Statements.Bu.last h7 hN⟩
    rw [if_neg (Nat.not_lt.mpr hN)] at h
    cases h
    rw [if_neg (Nat.not_lt.mpr h7)] at h
    rcases Classical.em (b < 2 ^ 8 ∧ N > 7) with hc | hc
    rw [if_pos hc] at h
    generalize hr : Statements.decodeU (N - 7) tl = r at h
    cases r with
    | none => cases h
    | some p =>
      cases p with
      | mk m rest' =>
        injection h with h
        injection h with h1 h2
        subst h1
        subst h2
        rcases ih (N - 7) m rest' hr with ⟨code, hcode, hBu⟩
        subst hcode
        exact ⟨b :: code, rfl, Statements.Bu.more hc.left h7 hc.right hBu⟩
    rw [if_neg hc] at h
    cases h

/-- An encoding is read back whatever follows it, by induction on the derivation. -/
theorem decode_u_complete {N n : Nat} {code : List Nat} (h : Statements.Bu N code n) :
    ∀ rest : List Nat, Statements.decodeU N (code ++ rest) = some (n, rest) := by
  induction h with
  | last h7 hN =>
    intro rest
    simp only [List.cons_append, List.nil_append]
    unfold Statements.decodeU
    rw [if_pos h7, if_pos hN]
  | more h8 h7 hN _ ih =>
    intro rest
    simp only [List.cons_append]
    unfold Statements.decodeU
    rw [if_neg (Nat.not_lt.mpr h7), if_pos ⟨h8, hN⟩, ih rest]

theorem _root_.Statements.decode_u_correct.solution : type_of% @Statements.decode_u_correct := by
  intro N bs rest n
  constructor
  exact decode_u_sound bs N n rest
  intro h
  rcases h with ⟨code, hcode, hBu⟩
  subst hcode
  exact decode_u_complete hBu rest
