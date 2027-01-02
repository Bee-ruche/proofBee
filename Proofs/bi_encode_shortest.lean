import Statements

/-- The encoder's loop, whatever its fuel, writes no more bytes than any encoding of the same value. -/
theorem encodeSAux_length_le {N : Nat} {bs : List Nat} {i : Int} (h : Statements.Bs N bs i) :
    ∀ fuel : Nat, (Statements.encodeSAux fuel i).length ≤ bs.length := by
  induction h with
  | @pos N n h1 h2 =>
    intro fuel
    cases fuel with
    | zero => exact Nat.le_refl 1
    | succ f =>
      have hc : -2 ^ 6 ≤ (n : Int) ∧ (n : Int) < 2 ^ 6 := by omega
      rw [Statements.encodeSAux, if_pos hc]
      exact Nat.le_refl 1
  | @neg N n h1 h2 h3 =>
    intro fuel
    cases fuel with
    | zero => exact Nat.le_refl 1
    | succ f =>
      have hc : -2 ^ 6 ≤ (n : Int) - 2 ^ 7 ∧ (n : Int) - 2 ^ 7 < 2 ^ 6 := by omega
      rw [Statements.encodeSAux, if_pos hc]
      exact Nat.le_refl 1
  | @more N n bs i h1 h2 h3 h4 ih =>
    intro fuel
    cases fuel with
    | zero => exact Nat.succ_le_succ (Nat.zero_le _)
    | succ f =>
      have hd : (2 ^ 7 * i + ((n : Int) - 2 ^ 7)) / 2 ^ 7 = i := by omega
      rw [Statements.encodeSAux]
      split
      exact Nat.succ_le_succ (Nat.zero_le _)
      rw [hd]
      exact Nat.succ_le_succ (ih f)

-- By induction on the derivation. A single byte is within the range by its side condition; for a longer encoding,
-- `2 ^ (N - 1) = 2 ^ (N - 7 - 1) * 2 ^ 7`, and the low seven bits add less than `2 ^ 7`.
theorem bs_range {N : Nat} {bs : List Nat} {i : Int} (h : Statements.Bs N bs i) :
    -2 ^ (N - 1) ≤ i ∧ i < 2 ^ (N - 1) := by
  induction h with
  | @pos N n h1 h2 =>
    have h3 : (n : Int) < 2 ^ (N - 1) := by exact_mod_cast h2
    omega
  | @neg N n h1 h2 h3 =>
    have h4 : (0 : Int) < 2 ^ (N - 1) := Int.pow_pos (by decide)
    omega
  | @more N n bs i h1 h2 h3 _ ih =>
    have e : N - 1 = (N - 7 - 1) + 7 := by omega
    have p : (2 : Int) ^ (N - 1) = 2 ^ (N - 7 - 1) * 2 ^ 7 := by
      rw [e, Int.pow_add]
    rw [p]
    obtain ⟨l, u⟩ := ih
    generalize (2 : Int) ^ (N - 7 - 1) = q at l u
    omega

-- The signed value read back from `n` is the value `i` that `bs` encodes, and the encoder is the shortest for `i`.
theorem _root_.Statements.bi_encode_shortest.solution : type_of% @Statements.bi_encode_shortest := by
  intro N bs n hN h
  obtain ⟨i, hb, hn⟩ := h
  have hr := bs_range hb
  have hv : (if n < 2 ^ (N - 1) then (n : Int) else (n : Int) - 2 ^ N) = i := by
    have e : N = (N - 1) + 1 := by omega
    have p : (2 : Int) ^ N = 2 ^ (N - 1) * 2 := by
      have q : (2 : Int) ^ ((N - 1) + 1) = 2 ^ (N - 1) * 2 := Int.pow_succ 2 (N - 1)
      rw [← e] at q
      exact q
    have c : (2 : Int) ^ (N - 1) = ((2 ^ (N - 1) : Nat) : Int) := by simp
    unfold Statements.invSigned at hn
    rw [p] at hn
    rw [p]
    rw [c] at hr hn
    rw [c]
    generalize (2 ^ (N - 1) : Nat) = k at hr hn
    split at hn <;> split <;> omega
  rw [hv]
  exact encodeSAux_length_le hb i.natAbs
