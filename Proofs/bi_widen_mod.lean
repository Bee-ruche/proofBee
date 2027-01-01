import Statements

open Statements

/-- A sequence gives one signed value, whatever the two widths it is read at. -/
theorem bwm_unique {N : Nat} {bs : List Nat} {i : Int} (h : Bs N bs i) :
    ∀ (M : Nat) (j : Int), Bs M bs j → i = j := by
  induction h with
  | pos h1 h2 =>
    intro M j h'
    cases h' <;> omega
  | neg h1 h2 h3 =>
    intro M j h'
    cases h' <;> omega
  | more h1 h2 h3 h4 ih =>
    intro M j h'
    cases h' with
    | pos a b => omega
    | neg a b c => omega
    | more a b c d =>
      have e := ih _ _ d
      rw [e]

/-- The signed value lies in the range of `sN(N)`. -/
theorem bwm_range {N : Nat} {bs : List Nat} {i : Int} (h : Bs N bs i) :
    -2 ^ (N - 1) ≤ i ∧ i < 2 ^ (N - 1) := by
  induction h with
  | @pos N n h1 h2 =>
    have e : (n : Int) < 2 ^ (N - 1) := by exact_mod_cast h2
    constructor <;> omega
  | @neg N n h1 h2 h3 =>
    have e : (0 : Int) < 2 ^ (N - 1) := Int.pow_pos (by decide)
    constructor <;> omega
  | @more N n bs i h1 h2 h3 h4 ih =>
    have e : (2 : Int) ^ (N - 1) = 2 ^ (N - 7 - 1) * 2 ^ 7 := by
      rw [← Int.pow_add]
      have k : N - 7 - 1 + 7 = N - 1 := by omega
      rw [k]
    have l := ih.left
    have r := ih.right
    rw [e]
    constructor <;> omega

/-- Inside the range, the unsigned representative is the remainder by `2^N`. -/
theorem bwm_inv {N : Nat} {i : Int} (l : -2 ^ (N - 1) ≤ i) (r : i < 2 ^ (N - 1)) :
    (invSigned N i : Int) = i % 2 ^ N := by
  have p : (0 : Int) < 2 ^ (N - 1) := Int.pow_pos (by decide)
  have q : (2 : Int) ^ (N - 1) ≤ 2 ^ N ∧ (0 ≤ i ∨ 0 ≤ i + 2 ^ N) := by
    cases N with
    | zero =>
      have z : (2 : Int) ^ (0 - 1) = 1 := rfl
      have z' : (2 : Int) ^ 0 = 1 := rfl
      omega
    | succ k =>
      have s : (2 : Int) ^ (k + 1) = 2 ^ k * 2 := Int.pow_succ 2 k
      have t : k + 1 - 1 = k := rfl
      rw [t] at l r p
      rw [t, s]
      omega
  have q1 := q.left
  have q2 := q.right
  unfold invSigned
  split
  all_goals rename_i c
  all_goals generalize (2 : Int) ^ N = B at *
  rw [Int.toNat_of_nonneg c]
  exact (Int.emod_eq_of_lt c (by omega)).symm
  have c' : 0 ≤ i + B := by omega
  rw [Int.toNat_of_nonneg c', ← Int.add_emod_right i B]
  exact (Int.emod_eq_of_lt c' (by omega)).symm

theorem _root_.Statements.bi_widen_mod.solution : type_of% @Statements.bi_widen_mod := by
  intro N M bs n m h₁ h₂ hNM
  obtain ⟨i, hi, en⟩ := h₁
  obtain ⟨j, hj, em⟩ := h₂
  have e := bwm_unique hi M j hj
  subst e
  have ri := bwm_range hi
  have rj := bwm_range hj
  have a := bwm_inv ri.left ri.right
  have b := bwm_inv rj.left rj.right
  rw [← en] at a
  rw [← em] at b
  have d : (2 : Int) ^ N ∣ 2 ^ M := by
    refine ⟨2 ^ (M - N), ?_⟩
    rw [← Int.pow_add]
    have k : N + (M - N) = M := by omega
    rw [k]
  have g : (n : Int) = (m : Int) % 2 ^ N := by
    rw [a, b, Int.emod_emod_of_dvd i d]
  exact_mod_cast g
