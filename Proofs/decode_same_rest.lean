import Statements

/-- A first byte below `2 ^ 7` ends the unsigned reading: the rest is the tail. -/
theorem same_rest_u_last (N b n : Nat) (t r : List Nat) (hb : b < 2 ^ 7)
    (h : Statements.decodeU N (b :: t) = some (n, r)) : t = r := by
  rw [Statements.decodeU, if_pos hb] at h
  split at h
  exact congrArg Prod.snd (Option.some.inj h)
  exact absurd h (by simp)

/-- A first byte below `2 ^ 7` ends the signed reading: the rest is the tail. -/
theorem same_rest_s_last (M b : Nat) (i : Int) (t s : List Nat) (hb : b < 2 ^ 7)
    (h : Statements.decodeS M (b :: t) = some (i, s)) : t = s := by
  rw [Statements.decodeS] at h
  split at h
  split at h
  exact congrArg Prod.snd (Option.some.inj h)
  exact absurd h (by simp)
  split at h
  exact congrArg Prod.snd (Option.some.inj h)
  exact absurd h (by simp)

/-- From `2 ^ 7` on, the unsigned reading goes on with the tail and keeps its rest. -/
theorem same_rest_u_more (N b n : Nat) (t r : List Nat) (hb : 2 ^ 7 ≤ b)
    (h : Statements.decodeU N (b :: t) = some (n, r)) :
    Exists fun m => Statements.decodeU (N - 7) t = some (m, r) := by
  rw [Statements.decodeU, if_neg (Nat.not_lt.mpr hb)] at h
  split at h
  generalize hd : Statements.decodeU (N - 7) t = d at h
  cases d
  exact absurd h (by simp)
  rename_i p
  have hr : p.snd = r := congrArg Prod.snd (Option.some.inj h)
  exact ⟨p.fst, by rw [← hr]⟩
  exact absurd h (by simp)

/-- From `2 ^ 7` on, the signed reading goes on with the tail and keeps its rest. -/
theorem same_rest_s_more (M b : Nat) (i : Int) (t s : List Nat) (hb : 2 ^ 7 ≤ b)
    (h : Statements.decodeS M (b :: t) = some (i, s)) :
    Exists fun j => Statements.decodeS (M - 7) t = some (j, s) := by
  rw [Statements.decodeS, if_neg (by omega), if_neg (Nat.not_lt.mpr hb)] at h
  split at h
  generalize hd : Statements.decodeS (M - 7) t = d at h
  cases d
  exact absurd h (by simp)
  rename_i p
  have hs : p.snd = s := congrArg Prod.snd (Option.some.inj h)
  exact ⟨p.fst, by rw [← hs]⟩
  exact absurd h (by simp)

theorem same_rest_aux (bs : List Nat) : ∀ (N M : Nat) (r s : List Nat) (n : Nat) (i : Int),
    Statements.decodeU N bs = some (n, r) → Statements.decodeS M bs = some (i, s) → r = s := by
  induction bs with
  | nil =>
    intro N M r s n i h₁ h₂
    rw [Statements.decodeU] at h₁
    exact absurd h₁ (by simp)
  | cons b t ih =>
    intro N M r s n i h₁ h₂
    rcases Nat.lt_or_ge b (2 ^ 7) with hb | hb
    exact (same_rest_u_last N b n t r hb h₁).symm.trans (same_rest_s_last M b i t s hb h₂)
    rcases same_rest_u_more N b n t r hb h₁ with ⟨m, hm⟩
    rcases same_rest_s_more M b i t s hb h₂ with ⟨j, hj⟩
    exact ih (N - 7) (M - 7) r s m j hm hj

theorem _root_.Statements.decode_same_rest.solution : type_of% @Statements.decode_same_rest := by
  intro N M bs r s n i h₁ h₂
  exact same_rest_aux bs N M r s n i h₁ h₂
