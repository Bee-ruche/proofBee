import Statements

open Statements

theorem same_bytes_bs_of_bu {N : Nat} {bs : List Nat} {n : Nat} (h : Bu N bs n) :
    ∀ k, 0 < k → N = 7 * k → ∃ i, Bs N bs i := by
  induction h with
  | @last N n h7 hN =>
    intro k hk hNk
    have hp : 2 ^ 6 ≤ 2 ^ (N - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    by_cases h6 : n < 2 ^ 6
    · exact ⟨_, Bs.pos h6 (Nat.lt_of_lt_of_le h6 hp)⟩
    · have hi : (2 : Int) ^ 6 ≤ 2 ^ (N - 1) := by exact_mod_cast hp
      have hn : (2 : Int) ^ 6 ≤ (n : Int) := by exact_mod_cast Nat.le_of_not_lt h6
      refine ⟨_, Bs.neg (Nat.le_of_not_lt h6) h7 ?_⟩
      generalize (2 : Int) ^ (N - 1) = p at hi
      omega
  | more h8 h7 hN _ ih =>
    intro k hk hNk
    obtain ⟨i, hi⟩ := ih (k - 1) (by omega) (by omega)
    exact ⟨_, Bs.more h8 h7 hN hi⟩

theorem same_bytes_bu_of_bs {N : Nat} {bs : List Nat} {i : Int} (h : Bs N bs i) :
    ∀ k, 0 < k → N = 7 * k → ∃ n, Bu N bs n := by
  induction h with
  | @pos N n h6 hN =>
    intro k hk hNk
    have hp : 2 ^ 7 ≤ 2 ^ N := Nat.pow_le_pow_right (by decide) (by omega)
    have h7 : n < 2 ^ 7 := Nat.lt_trans h6 (by decide)
    exact ⟨_, Bu.last h7 (Nat.lt_of_lt_of_le h7 hp)⟩
  | @neg N n h6 h7 hN =>
    intro k hk hNk
    have hp : 2 ^ 7 ≤ 2 ^ N := Nat.pow_le_pow_right (by decide) (by omega)
    exact ⟨_, Bu.last h7 (Nat.lt_of_lt_of_le h7 hp)⟩
  | more h8 h7 hN _ ih =>
    intro k hk hNk
    obtain ⟨n, hn⟩ := ih (k - 1) (by omega) (by omega)
    exact ⟨_, Bu.more h8 h7 hN hn⟩

theorem _root_.Statements.bu_bs_same_bytes.solution : type_of% @Statements.bu_bs_same_bytes := by
  intro k bs hk
  constructor
  · rintro ⟨n, hn⟩
    exact same_bytes_bs_of_bu hn k hk rfl
  · rintro ⟨i, hi⟩
    exact same_bytes_bu_of_bs hi k hk rfl
