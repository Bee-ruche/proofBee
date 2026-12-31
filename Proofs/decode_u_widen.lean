import Statements

theorem decodeU_widen_aux (bs : List Nat) : ∀ (N M n : Nat) (rest : List Nat),
    Statements.decodeU N bs = some (n, rest) → N ≤ M → Statements.decodeU M bs = some (n, rest) := by
  induction bs with
  | nil =>
    intro N M n rest h hNM
    simp [Statements.decodeU] at h
  | cons b bs ih =>
    intro N M n rest h hNM
    have hpow : 2 ^ N ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) hNM
    unfold Statements.decodeU at h
    unfold Statements.decodeU
    rcases Nat.lt_or_ge b (2 ^ 7) with hb | hb
    rw [if_pos hb] at h
    rw [if_pos hb]
    rcases Nat.lt_or_ge b (2 ^ N) with hn | hn
    rw [if_pos hn] at h
    rw [if_pos (Nat.lt_of_lt_of_le hn hpow)]
    exact h
    rw [if_neg (Nat.not_lt.mpr hn)] at h
    exact absurd h (by simp)
    rw [if_neg (Nat.not_lt.mpr hb)] at h
    rw [if_neg (Nat.not_lt.mpr hb)]
    rcases Classical.em (b < 2 ^ 8 ∧ N > 7) with hc | hc
    rw [if_pos hc] at h
    rw [if_pos (And.intro hc.left (Nat.lt_of_lt_of_le hc.right hNM))]
    generalize hd : Statements.decodeU (N - 7) bs = r at h
    cases r
    exact absurd h (by simp)
    rename_i p
    rw [ih (N - 7) (M - 7) p.fst p.snd hd (Nat.sub_le_sub_right hNM 7)]
    exact h
    rw [if_neg hc] at h
    exact absurd h (by simp)

theorem _root_.Statements.decode_u_widen.solution : type_of% @Statements.decode_u_widen := by
  intro N M bs rest n h hNM
  exact decodeU_widen_aux bs N M n rest h hNM
