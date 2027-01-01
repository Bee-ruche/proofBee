import Statements

theorem bu_not_nil {N n : Nat} (h : Statements.Bu N [] n) : False := by
  cases h

theorem bu_cons_inv {N b n : Nat} {bs : List Nat} (h : Statements.Bu N (b :: bs) n) :
    (bs = [] ∧ b < 2 ^ 7 ∧ b < 2 ^ N) ∨
      (b < 2 ^ 8 ∧ b ≥ 2 ^ 7 ∧ N > 7 ∧ ∃ m, Statements.Bu (N - 7) bs m) := by
  cases h with
  | last h1 h2 => exact Or.inl ⟨rfl, h1, h2⟩
  | more h1 h2 h3 h4 => exact Or.inr ⟨h1, h2, h3, _, h4⟩

theorem bu_bound_cons (N : Nat) (t : List Nat) :
    (N > 7 ∧ (t = [] ∨ 7 * t.length < N - 7)) ↔ 7 * (t.length + 1) < N := by
  cases t with
  | nil => simp
  | cons c t =>
    simp only [List.length_cons, reduceCtorEq, false_or]
    omega

theorem _root_.Statements.bu_iff_bytes.solution : type_of% @Statements.bu_iff_bytes := by
  intro N init last
  induction init generalizing N with
  | nil =>
    constructor
    · intro ⟨n, h⟩
      rcases bu_cons_inv h with ⟨_, h1, h2⟩ | ⟨_, _, _, m, h4⟩
      · exact ⟨fun b hb => absurd hb List.not_mem_nil, Or.inl rfl, h1, h2⟩
      · exact (bu_not_nil h4).elim
    · intro ⟨_, _, h1, h2⟩
      exact ⟨last, Statements.Bu.last h1 h2⟩
  | cons b t ih =>
    have he : N - 7 * (b :: t).length = N - 7 - 7 * t.length := by
      rw [List.length_cons]; omega
    rw [he]
    constructor
    · intro ⟨n, h⟩
      rcases bu_cons_inv h with ⟨h0, _, _⟩ | ⟨h1, h2, h3, h4⟩
      · exact absurd h0 (by simp)
      · obtain ⟨g1, g2, g3, g4⟩ := (ih (N - 7)).mp h4
        refine ⟨?_, Or.inr ((bu_bound_cons N t).mp ⟨h3, g2⟩), g3, g4⟩
        intro c hc
        rcases List.mem_cons.mp hc with hc | hc
        · rw [hc]; exact ⟨h2, h1⟩
        · exact g1 c hc
    · intro ⟨g1, g2, g3, g4⟩
      have hl : 7 * (t.length + 1) < N := by
        rcases g2 with g2 | g2
        · exact absurd g2 (by simp)
        · exact g2
      obtain ⟨h3, h4⟩ := (bu_bound_cons N t).mpr hl
      obtain ⟨h2, h1⟩ := g1 b (List.mem_cons.mpr (Or.inl rfl))
      obtain ⟨m, hm⟩ := (ih (N - 7)).mpr
        ⟨fun c hc => g1 c (List.mem_cons.mpr (Or.inr hc)), h4, g3, g4⟩
      exact ⟨_, Statements.Bu.more h1 h2 h3 hm⟩
