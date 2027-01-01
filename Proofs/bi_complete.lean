import Statements

open Statements

/-- Every `sN(N)` value has an encoding: by the width, seven bits a byte until one byte is enough. -/
theorem bi_complete_signed (k : Nat) : ∀ (N : Nat) (i : Int), N ≤ k → 0 < N → -2 ^ (N - 1) ≤ i → i < 2 ^ (N - 1) →
    Exists fun bs => Bs N bs i := by
  induction k with
  | zero => intro N i hk hN; omega
  | succ k ih =>
    intro N i hk hN h₁ h₂
    rcases Nat.lt_or_ge 7 N with h7 | h7
    · -- a wide value: the low seven bits, then the rest at the width N - 7
      have e : (2 : Int) ^ (N - 1) = 2 ^ (N - 7 - 1) * 2 ^ 7 := by
        rw [← Int.pow_add]
        congr 1
        omega
      rw [e] at h₁ h₂
      obtain ⟨bs, hbs⟩ := ih (N - 7) (i / 2 ^ 7) (by omega) (by omega) (by omega) (by omega)
      have h := Bs.more (N := N) (n := (i % 2 ^ 7).toNat + 2 ^ 7) (by omega) (by omega) h7 hbs
      have v : 2 ^ 7 * (i / 2 ^ 7) + ((((i % 2 ^ 7).toNat + 2 ^ 7 : Nat) : Int) - 2 ^ 7) = i := by omega
      rw [v] at h
      exact ⟨_, h⟩
    · -- a narrow one: a single byte
      have b : (2 : Nat) ^ (N - 1) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
      have c : (2 : Int) ^ (N - 1) = ((2 ^ (N - 1) : Nat) : Int) := by simp
      rw [c] at h₁ h₂
      rcases Int.lt_or_le i 0 with hi | hi
      · have h := Bs.neg (N := N) (n := (i + 2 ^ 7).toNat) (by omega) (by omega) (by rw [c]; omega)
        have v : (((i + 2 ^ 7).toNat : Nat) : Int) - 2 ^ 7 = i := by omega
        rw [v] at h
        exact ⟨_, h⟩
      · have h := Bs.pos (N := N) (n := i.toNat) (by omega) (by omega)
        have v : ((i.toNat : Nat) : Int) = i := by omega
        rw [v] at h
        exact ⟨_, h⟩

theorem _root_.Statements.bi_complete.solution : type_of% @Statements.bi_complete := by
  intro N n hN hn
  have d : (2 : Nat) ^ N = 2 ^ (N - 1) * 2 := by
    rw [← Nat.pow_succ]
    congr 1
    omega
  have c : (2 : Int) ^ (N - 1) = ((2 ^ (N - 1) : Nat) : Int) := by simp
  have c' : (2 : Int) ^ N = ((2 ^ N : Nat) : Int) := by simp
  rcases Nat.lt_or_ge n (2 ^ (N - 1)) with h | h
  · obtain ⟨bs, hbs⟩ := bi_complete_signed N N (n : Int) (Nat.le_refl N) hN (by rw [c]; omega) (by rw [c]; omega)
    refine ⟨bs, (n : Int), hbs, ?_⟩
    unfold invSigned
    rw [if_pos (by omega)]
    omega
  · obtain ⟨bs, hbs⟩ := bi_complete_signed N N ((n : Int) - 2 ^ N) (Nat.le_refl N) hN
      (by rw [c, c']; omega) (by rw [c, c']; omega)
    refine ⟨bs, (n : Int) - 2 ^ N, hbs, ?_⟩
    unfold invSigned
    rw [if_neg (by rw [c']; omega)]
    omega
