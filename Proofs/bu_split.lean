import Statements

theorem bu_split_cons (N b m : Nat) (bs : List Nat) (h1 : 2 ^ 7 ≤ b) (h2 : b < 2 ^ 8) (hN : 7 < N)
    (h : Statements.Bu (N - 7) bs m) : Statements.Bu N (b :: bs) (b % 2 ^ 7 + 2 ^ 7 * m) := by
  have e : b % 2 ^ 7 + 2 ^ 7 * m = 2 ^ 7 * m + (b - 2 ^ 7) := by omega
  rw [e]
  exact Statements.Bu.more h2 h1 hN h

theorem bu_split_aux (init bs : List Nat) : ∀ (N n : Nat), (∀ b, b ∈ init → 2 ^ 7 ≤ b ∧ b < 2 ^ 8) →
    7 * init.length < N →
    (Statements.Bu N (init ++ bs) n ↔
      Exists fun m => Statements.Bu (N - 7 * init.length) bs m ∧
        n = init.foldr (fun b acc => b % 2 ^ 7 + 2 ^ 7 * acc) m) := by
  induction init with
  | nil =>
    intro N n hc room
    constructor
    intro h
    exact ⟨n, h, rfl⟩
    intro ⟨m, h, e⟩
    rw [e]
    exact h
  | cons b init ih =>
    intro N n hc room
    have hb := hc b (List.mem_cons_self)
    have hc' : ∀ x, x ∈ init → 2 ^ 7 ≤ x ∧ x < 2 ^ 8 := fun x hx => hc x (List.mem_cons_of_mem b hx)
    rw [List.length_cons] at room
    have room' : 7 * init.length < N - 7 := by omega
    have hN : 7 < N := by omega
    have e : N - 7 * (b :: init).length = N - 7 - 7 * init.length := by
      rw [List.length_cons]
      omega
    rw [e]
    constructor
    intro h
    rw [List.cons_append] at h
    generalize hl : b :: (init ++ bs) = l at h
    cases h with
    | last h1 h2 =>
      injection hl with h3 h4
      omega
    | more h1 h2 h3 h4 =>
      injection hl with h5 h6
      subst h5
      subst h6
      have ⟨m, hm, em⟩ := (ih (N - 7) _ hc' room').mp h4
      refine ⟨m, hm, ?_⟩
      rw [List.foldr_cons, ← em]
      omega
    intro ⟨m, hm, em⟩
    rw [em, List.foldr_cons, List.cons_append]
    exact bu_split_cons N b _ _ hb.left hb.right hN ((ih (N - 7) _ hc' room').mpr ⟨m, hm, rfl⟩)

theorem _root_.Statements.bu_split.solution : type_of% @Statements.bu_split := by
  intro N init bs n hc room
  exact bu_split_aux init bs N n hc room
