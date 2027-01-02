import Statements

/-- A signed value lies in its range (at `N = 0` too, where `2 ^ (N - 1)` is 1). -/
theorem bi_complement_range {N : Nat} {bs : List Nat} {i : Int} (h : Statements.Bs N bs i) :
    -((2 ^ (N - 1) : Nat) : Int) ≤ i ∧ i < ((2 ^ (N - 1) : Nat) : Int) := by
  induction h with
  | pos h₁ h₂ => omega
  | @neg N n h₁ h₂ h₃ =>
    have e : ((2 ^ (N - 1) : Nat) : Int) = 2 ^ (N - 1) := by simp
    rw [e]
    have hp : (0 : Int) < 2 ^ (N - 1) := Int.pow_pos (by decide)
    omega
  | @more N n bs i h₁ h₂ h₃ _ ih =>
    have e : 2 ^ (N - 1) = 2 ^ 7 * 2 ^ (N - 7 - 1) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [e]
    omega

/-- Flipping the low seven bits of every byte takes an encoding of `i` to one of `-i - 1`. -/
theorem bi_complement_signed {N : Nat} {bs : List Nat} {i : Int} (h : Statements.Bs N bs i) :
    Statements.Bs N (bs.map (fun b => b / 2 ^ 7 * 2 ^ 7 + (2 ^ 7 - 1 - b % 2 ^ 7))) (-i - 1) := by
  induction h with
  | @pos N n h₁ h₂ =>
    have e : ((2 ^ (N - 1) : Nat) : Int) = 2 ^ (N - 1) := by simp
    have hb : n / 2 ^ 7 * 2 ^ 7 + (2 ^ 7 - 1 - n % 2 ^ 7) = 127 - n := by omega
    have hi : -(n : Int) - 1 = ((127 - n : Nat) : Int) - 2 ^ 7 := by omega
    simp only [List.map_cons, List.map_nil]
    rw [hb, hi]
    refine Statements.Bs.neg (by omega) (by omega) ?_
    rw [← e]
    omega
  | @neg N n h₁ h₂ h₃ =>
    have e : ((2 ^ (N - 1) : Nat) : Int) = 2 ^ (N - 1) := by simp
    rw [← e] at h₃
    have hb : n / 2 ^ 7 * 2 ^ 7 + (2 ^ 7 - 1 - n % 2 ^ 7) = 127 - n := by omega
    have hi : -((n : Int) - 2 ^ 7) - 1 = ((127 - n : Nat) : Int) := by omega
    simp only [List.map_cons, List.map_nil]
    rw [hb, hi]
    exact Statements.Bs.pos (by omega) (by omega)
  | @more N n bs i h₁ h₂ h₃ _ ih =>
    have hb : n / 2 ^ 7 * 2 ^ 7 + (2 ^ 7 - 1 - n % 2 ^ 7) = 383 - n := by omega
    have hi : -(2 ^ 7 * i + ((n : Int) - 2 ^ 7)) - 1
        = 2 ^ 7 * (-i - 1) + (((383 - n : Nat) : Int) - 2 ^ 7) := by omega
    rw [List.map_cons, hb, hi]
    exact Statements.Bs.more (by omega) (by omega) h₃ ih

theorem _root_.Statements.bi_complement.solution : type_of% @Statements.bi_complement := by
  intro N bs n h
  obtain ⟨i, hi, hn⟩ := h
  refine ⟨-i - 1, bi_complement_signed hi, ?_⟩
  have hr := bi_complement_range hi
  have hle : 2 ^ (N - 1) ≤ 2 ^ N := Nat.pow_le_pow_right (by decide) (by omega)
  have e : ((2 ^ N : Nat) : Int) = 2 ^ N := by simp
  rw [hn]
  unfold Statements.invSigned
  rw [← e]
  split <;> split <;> omega
