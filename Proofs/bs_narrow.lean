import Statements

/-- A signed encoding has at least one byte. -/
theorem bs_narrow_length_pos {M : Nat} {bs : List Nat} {i : Int} (h : Statements.Bs M bs i) : 0 < bs.length := by
  cases h <;> simp

theorem bs_narrow_aux {M : Nat} {bs : List Nat} {i : Int} (h : Statements.Bs M bs i) :
    ∀ N : Nat, 0 < N → -2 ^ (N - 1) ≤ i → i < 2 ^ (N - 1) → bs.length ≤ (N + 6) / 7 → Statements.Bs N bs i := by
  induction h with
  | pos h1 _ =>
    intro N _ _ hhi _
    exact Statements.Bs.pos h1 (by exact_mod_cast hhi)
  | neg h1 h2 _ =>
    intro N _ hlo _ _
    exact Statements.Bs.neg h1 h2 (by omega)
  | more h1 h2 _ hb ih =>
    intro N _ hlo hhi hl
    have hpos := bs_narrow_length_pos hb
    simp only [List.length_cons] at hl
    have hN : N > 7 := by omega
    have hp : (2 : Int) ^ (N - 1) = 2 ^ (N - 7 - 1) * 2 ^ 7 := by
      rw [← Int.pow_add]
      congr 1
      omega
    rw [hp] at hlo hhi
    exact Statements.Bs.more h1 h2 hN (ih (N - 7) (by omega) (by omega) (by omega) (by omega))

theorem _root_.Statements.bs_narrow.solution : type_of% @Statements.bs_narrow :=
  fun N _ _ _ hN h h₁ h₂ hl => bs_narrow_aux h N hN h₁ h₂ hl
