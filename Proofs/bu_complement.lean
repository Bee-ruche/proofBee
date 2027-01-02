import Statements

theorem bu_complement_bound {N : Nat} {bs : List Nat} {n : Nat} (h : Statements.Bu N bs n) :
    n < 2 ^ (7 * bs.length) ∧ 0 < bs.length := by
  induction h with
  | last h₁ h₂ => exact ⟨by simpa using h₁, by simp⟩
  | @more N n m bs h₁ h₂ h₃ h₄ ih =>
    obtain ⟨ih, _⟩ := ih
    have e : 2 ^ (7 * (n :: bs).length) = 2 ^ 7 * 2 ^ (7 * bs.length) := by
      rw [List.length_cons, Nat.mul_add, Nat.pow_add, Nat.mul_comm]
    rw [e]
    refine ⟨?_, by simp⟩
    generalize 2 ^ (7 * bs.length) = p at ih
    omega

theorem _root_.Statements.bu_complement.solution : type_of% @Statements.bu_complement := by
  intro N bs n h
  induction h with
  | @last N n h₁ h₂ =>
    have b : n / 2 ^ 7 * 2 ^ 7 + (2 ^ 7 - 1 - n % 2 ^ 7) = 2 ^ 7 - 1 - n := by omega
    have l : 7 * [n].length = 7 := rfl
    rw [l, List.map_cons, List.map_nil, b]
    exact Statements.Bu.last (by omega) (by omega)
  | @more N n m bs h₁ h₂ h₃ h₄ ih =>
    obtain ⟨hm, hl⟩ := bu_complement_bound h₄
    have e : 2 ^ (7 * (n :: bs).length) = 2 ^ 7 * 2 ^ (7 * bs.length) := by
      rw [List.length_cons, Nat.mul_add, Nat.pow_add, Nat.mul_comm]
    have w : 7 * (n :: bs).length - 7 = 7 * bs.length := by
      rw [List.length_cons]; omega
    have g : 7 * (n :: bs).length > 7 := by
      rw [List.length_cons]; omega
    have v : 2 ^ (7 * (n :: bs).length) - 1 - (2 ^ 7 * m + (n - 2 ^ 7)) =
        2 ^ 7 * (2 ^ (7 * bs.length) - 1 - m) +
          (n / 2 ^ 7 * 2 ^ 7 + (2 ^ 7 - 1 - n % 2 ^ 7) - 2 ^ 7) := by
      rw [e]
      generalize 2 ^ (7 * bs.length) = p at hm
      omega
    rw [v, List.map_cons]
    refine Statements.Bu.more (by omega) (by omega) g ?_
    rw [w]
    exact ih
