import Statements

open Statements

/-- An encoding at a width is an encoding of the same signed value at any larger width. -/
theorem bse_widen {N : Nat} {bs : List Nat} {i : Int} (h : Bs N bs i) :
    ∀ M : Nat, N ≤ M → Bs M bs i := by
  induction h with
  | pos h1 h2 =>
    intro M hNM
    exact Bs.pos h1 (Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right hNM 1)))
  | @neg N n h1 h2 h3 =>
    intro M hNM
    have hp : 2 ^ (N - 1) ≤ 2 ^ (M - 1) :=
      Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right hNM 1)
    have hz : (2 : Int) ^ (N - 1) ≤ 2 ^ (M - 1) := by exact_mod_cast hp
    exact Bs.neg h1 h2 (by omega)
  | more h1 h2 h3 _ ih =>
    intro M hNM
    exact Bs.more h1 h2 (Nat.lt_of_lt_of_le h3 hNM) (ih _ (Nat.sub_le_sub_right hNM 7))

/-- The signed value lies in the range of `sN(N)`. -/
theorem bse_range {N : Nat} {bs : List Nat} {i : Int} (h : Bs N bs i) :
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

-- The signed value is the same at both widths; only the power of two added to a negative one changes.
theorem _root_.Statements.bi_sign_extend.solution : type_of% @Statements.bi_sign_extend := by
  intro N M bs n hN h hNM
  obtain ⟨i, hi, en⟩ := h
  refine ⟨i, bse_widen hi M hNM, ?_⟩
  obtain ⟨l, r⟩ := bse_range hi
  have hs : 2 ^ N = 2 ^ (N - 1) * 2 := by
    rw [← Nat.pow_succ]
    have k : (N - 1).succ = N := by omega
    rw [k]
  have hle : 2 ^ N ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) hNM
  have cP : (2 : Int) ^ (N - 1) = ((2 ^ (N - 1) : Nat) : Int) := by rw [Int.natCast_pow]; rfl
  have cA : (2 : Int) ^ N = ((2 ^ N : Nat) : Int) := by rw [Int.natCast_pow]; rfl
  have cB : (2 : Int) ^ M = ((2 ^ M : Nat) : Int) := by rw [Int.natCast_pow]; rfl
  unfold invSigned at en
  unfold invSigned
  rw [cP] at l r
  rw [cA] at en
  rw [cB]
  generalize 2 ^ (N - 1) = P at *
  generalize 2 ^ N = A at *
  generalize 2 ^ M = B at *
  by_cases c : 0 ≤ i
  · rw [if_pos c] at en
    rw [if_pos c, if_pos (by omega)]
    exact en
  · rw [if_neg c] at en
    rw [if_neg c, if_neg (by omega)]
    omega
