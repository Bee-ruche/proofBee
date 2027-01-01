import Statements

/-- The rules of a single byte, as the statement writes them, at a width `N` and an exponent `e` that is `N - 1`. -/
theorem bsIffBytes_single (N e last : Nat) (he : N - 1 = e) :
    (Exists fun i => Statements.Bs N [last] i) ↔
      ((last < 2 ^ 6 ∧ last < 2 ^ e) ∨
        (2 ^ 6 ≤ last ∧ last < 2 ^ 7 ∧ (last : Int) ≥ 2 ^ 7 - 2 ^ e)) := by
  subst he
  constructor
  intro ⟨i, h⟩
  cases h with
  | pos h₁ h₂ => exact Or.inl ⟨h₁, h₂⟩
  | neg h₁ h₂ h₃ => exact Or.inr ⟨h₁, h₂, h₃⟩
  | more h₁ h₂ h₃ h₄ => cases h₄
  intro h
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂, h₃⟩
  exact ⟨_, Statements.Bs.pos h₁ h₂⟩
  exact ⟨_, Statements.Bs.neg h₁ h₂ h₃⟩

/-- A sequence of two bytes or more: its first byte continues, and the rest is generated at the width `N - 7`. -/
theorem bsIffBytes_cons (N b : Nat) (bs : List Nat) (hne : bs ≠ []) :
    (Exists fun i => Statements.Bs N (b :: bs) i) ↔
      ((2 ^ 7 ≤ b ∧ b < 2 ^ 8) ∧ 7 < N ∧ (Exists fun i => Statements.Bs (N - 7) bs i)) := by
  constructor
  intro ⟨i, h⟩
  cases h with
  | pos h₁ h₂ => exact absurd rfl hne
  | neg h₁ h₂ h₃ => exact absurd rfl hne
  | more h₁ h₂ h₃ h₄ => exact ⟨⟨h₂, h₁⟩, h₃, ⟨_, h₄⟩⟩
  intro ⟨⟨h₂, h₁⟩, h₃, ⟨i, h₄⟩⟩
  exact ⟨_, Statements.Bs.more h₁ h₂ h₃ h₄⟩

theorem _root_.Statements.bs_iff_bytes.solution : type_of% @Statements.bs_iff_bytes := by
  intro N init last
  induction init generalizing N with
  | nil =>
    have s := bsIffBytes_single N (N - 7 * ([] : List Nat).length - 1) last rfl
    constructor
    intro h
    exact ⟨fun b hb => absurd hb List.not_mem_nil, Or.inl rfl, s.mp h⟩
    intro ⟨_, _, h⟩
    exact s.mpr h
  | cons b t ih =>
    have c := bsIffBytes_cons N b (t ++ [last]) (by simp)
    have r := ih (N - 7)
    have e : N - 7 - 7 * t.length - 1 = N - 7 * (b :: t).length - 1 := by
      rw [List.length_cons]
      omega
    rw [e] at r
    constructor
    intro h
    have ⟨hb, hN, h'⟩ := c.mp h
    have ⟨ht, hl, hlast⟩ := r.mp h'
    refine ⟨?_, Or.inr ?_, hlast⟩
    intro x hx
    rcases List.mem_cons.mp hx with q | q
    rw [q]
    exact hb
    exact ht x q
    rw [List.length_cons]
    rcases hl with q | q
    rw [q, List.length_nil]
    omega
    omega
    intro ⟨hall, hl, hlast⟩
    have hlen : 7 * (b :: t).length < N := by
      rcases hl with q | q
      exact absurd q (List.cons_ne_nil b t)
      exact q
    rw [List.length_cons] at hlen
    exact c.mpr ⟨hall b List.mem_cons_self, by omega,
      r.mpr ⟨fun x hx => hall x (List.mem_cons_of_mem b hx), Or.inr (by omega), hlast⟩⟩
