import Statements

/-- Forward: an encoded value is in the range. For a longer encoding, `2 ^ (N - 1) = 2 ^ (N - 7 - 1) * 2 ^ 7`, and the
low seven bits add less than `2 ^ 7`. -/
theorem bs_values_iff_range {N : Nat} {bs : List Nat} {i : Int} (h : Statements.Bs N bs i) :
    -2 ^ (N - 1) ≤ i ∧ i < 2 ^ (N - 1) := by
  induction h with
  | @pos N n h1 h2 =>
    have h3 : (n : Int) < 2 ^ (N - 1) := by exact_mod_cast h2
    omega
  | @neg N n h1 h2 h3 =>
    have h4 : (0 : Int) < 2 ^ (N - 1) := Int.pow_pos (by decide)
    omega
  | @more N n bs i h1 h2 h3 _ ih =>
    have p : (2 : Int) ^ (N - 1) = 2 ^ (N - 7 - 1) * 2 ^ 7 := by
      rw [← Int.pow_add]
      exact congrArg (fun k => (2 : Int) ^ k) (by omega)
    rw [p]
    obtain ⟨l, u⟩ := ih
    generalize (2 : Int) ^ (N - 7 - 1) = q at l u
    omega

/-- Backward, by strong induction on the width: a value of seven signed bits is one byte; any other value of the range
needs `N > 7`, and its quotient by `2 ^ 7` is in the range of width `N - 7`. -/
theorem bs_values_iff_exists (N : Nat) : ∀ i : Int, -2 ^ (N - 1) ≤ i → i < 2 ^ (N - 1) →
    ∃ bs, Statements.Bs N bs i := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro i h₁ h₂
    have c : ((2 ^ (N - 1) : Nat) : Int) = 2 ^ (N - 1) := by
      rw [Int.natCast_pow]
      rfl
    by_cases s : -2 ^ 6 ≤ i ∧ i < 2 ^ 6
    · obtain ⟨l, u⟩ := s
      by_cases z : 0 ≤ i
      · have b := @Statements.Bs.pos N i.toNat (by omega) (by omega)
        have e : ((i.toNat : Nat) : Int) = i := by omega
        rw [e] at b
        exact ⟨_, b⟩
      · have b := @Statements.Bs.neg N (i + 2 ^ 7).toNat (by omega) (by omega) (by omega)
        have e : (((i + 2 ^ 7).toNat : Nat) : Int) - 2 ^ 7 = i := by omega
        rw [e] at b
        exact ⟨_, b⟩
    · have big : N > 7 := by
        rcases Nat.lt_or_ge 7 N with g | g
        · exact g
        · have p : 2 ^ (N - 1) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
          omega
      have p : (2 : Int) ^ (N - 1) = 2 ^ (N - 7 - 1) * 2 ^ 7 := by
        rw [← Int.pow_add]
        exact congrArg (fun k => (2 : Int) ^ k) (by omega)
      obtain ⟨bs, r⟩ := ih (N - 7) (by omega) (i / 2 ^ 7) (by omega) (by omega)
      have b := @Statements.Bs.more N ((i % 2 ^ 7).toNat + 2 ^ 7) _ _ (by omega) (by omega) big r
      have e : 2 ^ 7 * (i / 2 ^ 7) + ((((i % 2 ^ 7).toNat + 2 ^ 7 : Nat) : Int) - 2 ^ 7) = i := by omega
      rw [e] at b
      exact ⟨_, b⟩

theorem _root_.Statements.bs_values_iff.solution : type_of% @Statements.bs_values_iff := by
  intro N i
  constructor
  · intro h
    obtain ⟨bs, h⟩ := h
    exact bs_values_iff_range h
  · intro h
    exact bs_values_iff_exists N i h.1 h.2
