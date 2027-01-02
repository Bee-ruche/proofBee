import Statements

/-- The groups of seven bits of `n` on `k` bytes, the continuation bit on each but the last. -/
def buDigits (n k : Nat) : List Nat :=
  (List.range k).map (fun j => n / 2 ^ (7 * j) % 2 ^ 7 + if j + 1 < k then 2 ^ 7 else 0)

theorem buDigits_length (n k : Nat) : (buDigits n k).length = k := by
  unfold buDigits
  rw [List.length_map, List.length_range]

theorem buDigits_one (n : Nat) (h : n < 2 ^ 7) : buDigits n 1 = [n] := by
  have e : buDigits n 1 = [n / 2 ^ (7 * 0) % 2 ^ 7 + 0] := rfl
  rw [e, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt h, Nat.add_zero]

theorem buDigits_succ (n k : Nat) (hk : 0 < k) :
    buDigits n (k + 1) = (n % 2 ^ 7 + 2 ^ 7) :: buDigits (n / 2 ^ 7) k := by
  unfold buDigits
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · rw [if_pos (by omega), Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  · apply List.map_congr_left
    intro j _
    show n / 2 ^ (7 * (j + 1)) % 2 ^ 7 + (if j + 1 + 1 < k + 1 then 2 ^ 7 else 0) =
      n / 2 ^ 7 / 2 ^ (7 * j) % 2 ^ 7 + (if j + 1 < k then 2 ^ 7 else 0)
    have e : 7 * (j + 1) = 7 + 7 * j := by omega
    rw [Nat.div_div_eq_div_mul, e, Nat.pow_add]
    by_cases h : j + 1 < k
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]

theorem pow_split7 (a : Nat) (h : 7 ≤ a) : 2 ^ a = 2 ^ 7 * 2 ^ (a - 7) := by
  rw [← Nat.pow_add]
  congr 1
  omega

theorem bu_digits_of {N : Nat} {bs : List Nat} {n : Nat} (h : Statements.Bu N bs n) :
    0 < N → n < 2 ^ N ∧ 0 < bs.length ∧ bs.length ≤ (N + 6) / 7 ∧ n < 2 ^ (7 * bs.length) ∧
      bs = buDigits n bs.length := by
  induction h with
  | @last N n h7 hn =>
    intro hN
    refine ⟨hn, Nat.zero_lt_one, ?_, h7, (buDigits_one n h7).symm⟩
    show 1 ≤ (N + 6) / 7
    omega
  | @more N n m bs h8 h7 hN7 _ ih =>
    intro _
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih (by omega)
    have p1 := pow_split7 N (by omega)
    have p2 := pow_split7 (7 * (bs.length + 1)) (by omega)
    have e : 7 * (bs.length + 1) - 7 = 7 * bs.length := by omega
    rw [e] at p2
    have hd : (2 ^ 7 * m + (n - 2 ^ 7)) / 2 ^ 7 = m := by omega
    have hm : (2 ^ 7 * m + (n - 2 ^ 7)) % 2 ^ 7 + 2 ^ 7 = n := by omega
    rw [List.length_cons]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    rw [buDigits_succ _ _ h2, hd, hm, ← h5]

theorem bu_of_digits (k : Nat) : ∀ N n : Nat, 0 < N → n < 2 ^ N → k + 1 ≤ (N + 6) / 7 →
    n < 2 ^ (7 * (k + 1)) → Statements.Bu N (buDigits n (k + 1)) n := by
  induction k with
  | zero =>
    intro N n _ hn _ h7
    rw [buDigits_one n h7]
    exact Statements.Bu.last h7 hn
  | succ k ih =>
    intro N n _ hn hk hb
    have p1 := pow_split7 N (by omega)
    have p2 := pow_split7 (7 * (k + 1 + 1)) (by omega)
    have e : 7 * (k + 1 + 1) - 7 = 7 * (k + 1) := by omega
    rw [e] at p2
    have h := ih (N - 7) (n / 2 ^ 7) (by omega) (by omega) (by omega) (by omega)
    have r := Statements.Bu.more (N := N) (n := n % 2 ^ 7 + 2 ^ 7) (by omega) (by omega) (by omega) h
    have v : 2 ^ 7 * (n / 2 ^ 7) + (n % 2 ^ 7 + 2 ^ 7 - 2 ^ 7) = n := by omega
    rw [v] at r
    rw [buDigits_succ n (k + 1) (by omega)]
    exact r

theorem _root_.Statements.bu_iff_digits.solution : type_of% @Statements.bu_iff_digits := by
  intro N bs n hN
  constructor
  · intro h
    exact bu_digits_of h hN
  · rintro ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨k, hk⟩ : ∃ k, bs.length = k + 1 := ⟨bs.length - 1, by omega⟩
    have h6 : bs = buDigits n bs.length := h5
    rw [hk] at h3 h4 h6
    rw [h6]
    exact bu_of_digits k N n hN h1 h3 h4
