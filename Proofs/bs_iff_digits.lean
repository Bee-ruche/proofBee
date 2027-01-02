import Statements

open Statements

/-- The `L` groups of seven bits of `i`, `2^7` added to each but the last. -/
def bidDig (i : Int) (L : Nat) : List Nat :=
  (List.range L).map (fun j => (i / 2 ^ (7 * j) % 2 ^ 7).toNat + if j + 1 < L then 2 ^ 7 else 0)

theorem bidDig_one (i : Int) : bidDig i 1 = [(i % 128).toNat] := by
  simp [bidDig, List.range_succ]

theorem bidDig_succ (i : Int) (k : Nat) :
    bidDig i (k + 2) = ((i % 128).toNat + 128) :: bidDig (i / 128) (k + 1) := by
  unfold bidDig
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · simp
  · apply List.map_congr_left
    intro j _
    have e : (2 : Int) ^ (7 * (j + 1)) = 128 * 2 ^ (7 * j) := by
      rw [show 7 * (j + 1) = 7 * j + 7 by omega, Int.pow_add, Int.mul_comm]
      rfl
    have c : (j + 1 + 1 < k + 2) = (j + 1 < k + 1) := by
      apply propext
      omega
    simp only [Function.comp, Nat.succ_eq_add_one]
    rw [e, ← Int.ediv_ediv_of_nonneg (by decide : (0 : Int) ≤ 128)]
    simp only [c]

theorem bidPow (a : Nat) : (2 : Int) ^ (a + 7) = 128 * 2 ^ a := by
  rw [Int.pow_add, Int.mul_comm]
  rfl

theorem bidForward {N : Nat} {bs : List Nat} {i : Int} (h : Bs N bs i) : 0 < N →
    (-2 ^ (N - 1) ≤ i ∧ i < 2 ^ (N - 1)) ∧ 0 < bs.length ∧ bs.length ≤ (N + 6) / 7 ∧
      (-2 ^ (7 * bs.length - 1) ≤ i ∧ i < 2 ^ (7 * bs.length - 1)) ∧ bs = bidDig i bs.length := by
  induction h with
  | @pos N n h1 h2 =>
    intro hN
    have h3 : (n : Int) < 2 ^ (N - 1) := by exact_mod_cast h2
    refine ⟨⟨by omega, h3⟩, by simp, by simp only [List.length_singleton]; omega, ?_, ?_⟩
    · simp only [List.length_singleton]
      omega
    · simp only [List.length_singleton]
      rw [bidDig_one]
      congr 1
      omega
  | @neg N n h1 h2 h3 =>
    intro hN
    have h4 : (0 : Int) < 2 ^ (N - 1) := Int.pow_pos (by decide)
    refine ⟨by omega, by simp, by simp only [List.length_singleton]; omega, ?_, ?_⟩
    · simp only [List.length_singleton]
      omega
    · simp only [List.length_singleton]
      rw [bidDig_one]
      congr 1
      omega
  | @more N n bs i h1 h2 h3 _ ih =>
    intro _
    obtain ⟨r, hl, hle, hw, hd⟩ := ih (by omega)
    obtain ⟨k, hk⟩ : ∃ k, bs.length = k + 1 := ⟨bs.length - 1, by omega⟩
    have p1 := bidPow (N - 7 - 1)
    rw [show N - 7 - 1 + 7 = N - 1 by omega] at p1
    have p2 := bidPow (7 * (k + 1) - 1)
    rw [show 7 * (k + 1) - 1 + 7 = 7 * (k + 2) - 1 by omega] at p2
    rw [hk] at hle hw hd
    have hk2 : (n :: bs).length = k + 2 := by simp [hk]
    rw [hk2]
    refine ⟨?_, by omega, by omega, ?_, ?_⟩
    · rw [p1]
      omega
    · rw [p2]
      omega
    · rw [bidDig_succ, show (2 ^ 7 * i + ((n : Int) - 2 ^ 7)) / 128 = i by omega, ← hd]
      congr 1
      omega

theorem bidBackward (k : Nat) : ∀ (N : Nat) (i : Int), 0 < N →
    (-2 ^ (N - 1) ≤ i ∧ i < 2 ^ (N - 1)) → k + 1 ≤ (N + 6) / 7 →
    (-2 ^ (7 * (k + 1) - 1) ≤ i ∧ i < 2 ^ (7 * (k + 1) - 1)) → Bs N (bidDig i (k + 1)) i := by
  induction k with
  | zero =>
    intro N i hN hr _ hw
    have hw' : -64 ≤ i ∧ i < 64 := hw
    rw [bidDig_one]
    by_cases h0 : 0 ≤ i
    · have hp : i.toNat < 2 ^ (N - 1) := by
        have : ((i.toNat : Nat) : Int) < ((2 ^ (N - 1) : Nat) : Int) := by
          rw [Int.toNat_of_nonneg h0, Int.natCast_pow]
          exact hr.2
        exact Int.ofNat_lt.mp this
      have h := Bs.pos (N := N) (n := i.toNat) (by omega) hp
      rw [Int.toNat_of_nonneg h0] at h
      rw [show (i % 128).toNat = i.toNat by omega]
      exact h
    · have h := Bs.neg (N := N) (n := (i % 128).toNat) (by omega) (by omega) (by omega)
      rw [show (((i % 128).toNat : Nat) : Int) - 2 ^ 7 = i by omega] at h
      exact h
  | succ k ih =>
    intro N i hN hr hle hw
    have p1 := bidPow (N - 7 - 1)
    rw [show N - 7 - 1 + 7 = N - 1 by omega] at p1
    have p2 := bidPow (7 * (k + 1) - 1)
    rw [show 7 * (k + 1) - 1 + 7 = 7 * (k + 1 + 1) - 1 by omega] at p2
    rw [p1] at hr
    rw [p2] at hw
    have h := Bs.more (N := N) (n := (i % 128).toNat + 128) (by omega) (by omega) (by omega)
      (ih (N - 7) (i / 128) (by omega) (by omega) (by omega) (by omega))
    rw [show 2 ^ 7 * (i / 128) + ((((i % 128).toNat + 128 : Nat) : Int) - 2 ^ 7) = i by omega] at h
    rw [bidDig_succ]
    exact h

theorem _root_.Statements.bs_iff_digits.solution : type_of% @Statements.bs_iff_digits := by
  intro N bs i hN
  constructor
  · intro h
    exact bidForward h hN
  · intro ⟨hr, hl, hle, hw, hd⟩
    obtain ⟨k, hk⟩ : ∃ k, bs.length = k + 1 := ⟨bs.length - 1, by omega⟩
    have hd' : bs = bidDig i bs.length := hd
    rw [hk] at hle hw hd'
    rw [hd']
    exact bidBackward k N i hN hr hle hw
