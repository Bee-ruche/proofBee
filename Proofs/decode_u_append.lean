import Statements

/-- The statement with the width, the rest and the value general, by induction on the bytes read. -/
theorem decode_u_append_aux (extra : List Nat) (bs : List Nat) :
    ∀ (N : Nat) (rest : List Nat) (n : Nat), Statements.decodeU N bs = some (n, rest) →
      Statements.decodeU N (bs ++ extra) = some (n, rest ++ extra) := by
  induction bs with
  | nil =>
    intro N rest n h
    rw [Statements.decodeU] at h
    cases h
  | cons b bs ih =>
    intro N rest n h
    rw [Statements.decodeU] at h
    rw [List.cons_append, Statements.decodeU]
    rcases Classical.em (b < 2 ^ 7) with h1 | h1
    rw [if_pos h1] at h
    rw [if_pos h1]
    rcases Classical.em (b < 2 ^ N) with h2 | h2
    rw [if_pos h2] at h
    rw [if_pos h2]
    cases h
    rfl
    rw [if_neg h2] at h
    cases h
    rw [if_neg h1] at h
    rw [if_neg h1]
    rcases Classical.em (b < 2 ^ 8 ∧ N > 7) with h3 | h3
    rw [if_pos h3] at h
    rw [if_pos h3]
    generalize hd : Statements.decodeU (N - 7) bs = r at h
    cases r with
    | none => cases h
    | some p =>
      rcases p with ⟨m, r'⟩
      rw [ih _ _ _ hd]
      have e := Prod.mk.inj (Option.some.inj h)
      have e1 := e.left
      have e2 := e.right
      subst e1
      subst e2
      rfl
    rw [if_neg h3] at h
    cases h

theorem _root_.Statements.decode_u_append.solution : type_of% @Statements.decode_u_append := by
  intro N bs extra rest n h
  exact decode_u_append_aux extra bs N rest n h
