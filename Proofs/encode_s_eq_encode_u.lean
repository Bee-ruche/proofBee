import Statements

/-- The logarithm of a number of two digits or more, from that of the number without its low digit. -/
theorem seqU_log2_step (n : Nat) (h : 128 ≤ n) : Nat.log2 n = Nat.log2 (n / 128) + 7 := by
  have hq : n / 128 ≠ 0 := by omega
  have hn : n ≠ 0 := by omega
  have h1 := (Nat.log2_eq_iff hq).1 rfl
  refine (Nat.log2_eq_iff hn).2 ?_
  generalize Nat.log2 (n / 128) = k at h1
  obtain ⟨ha, hb⟩ := h1
  have e1 : 2 ^ (k + 7) = 2 ^ k * 128 := by rw [Nat.pow_add]
  have e2 : 2 ^ (k + 7 + 1) = 2 ^ (k + 1) * 128 := by
    rw [show k + 7 + 1 = (k + 1) + 7 by omega, Nat.pow_add]
  rw [e1, e2]
  constructor <;> omega

/-- Both loops, each with enough fuel. -/
theorem seqU_aux (f : Nat) : ∀ g n : Nat, n ≤ f → n ≤ g →
    (Statements.encodeSAux f (n : Int) = Statements.encodeUAux g n ↔ Nat.log2 n % 7 ≠ 6) := by
  induction f with
  | zero =>
    intro g n hf _
    have h0 : n = 0 := by omega
    subst h0
    cases g <;> simp [Statements.encodeSAux, Statements.encodeUAux]
  | succ f ih =>
    intro g n hf hg
    cases g with
    | zero =>
      have h0 : n = 0 := by omega
      subst h0
      simp [Statements.encodeSAux, Statements.encodeUAux]
    | succ g =>
      have hm : ((n : Int) % 2 ^ 7).toNat = n % 2 ^ 7 := by omega
      have hd : (n : Int) / 2 ^ 7 = ((n / 2 ^ 7 : Nat) : Int) := by omega
      rw [Statements.encodeSAux, Statements.encodeUAux, hm, hd]
      by_cases h6 : n < 64
      · rw [if_pos (by omega), if_pos (by omega), Nat.mod_eq_of_lt (by omega)]
        have hl : Nat.log2 n < 6 := by
          by_cases h0 : n = 0
          · subst h0
            decide
          · exact (Nat.log2_lt h0).2 (by omega)
        constructor
        · intro _
          omega
        · intro _
          rfl
      · rw [if_neg (by omega)]
        by_cases h7 : n < 128
        · rw [if_pos (by omega)]
          have hl : Nat.log2 n = 6 := (Nat.log2_eq_iff (by omega)).2 (by omega)
          constructor
          · intro h
            have hh := (List.cons.inj h).1
            omega
          · intro h
            omega
        · rw [if_neg (by omega)]
          have hl := seqU_log2_step n (by omega)
          have hi := ih g (n / 2 ^ 7) (by omega) (by omega)
          have hs : Nat.log2 n % 7 = Nat.log2 (n / 2 ^ 7) % 7 := by
            rw [hl]
            exact Nat.add_mod_right _ 7
          rw [hs, ← hi]
          constructor
          · intro h
            exact (List.cons.inj h).2
          · intro h
            rw [h]

theorem _root_.Statements.encode_s_eq_encode_u.solution : type_of% @Statements.encode_s_eq_encode_u := by
  intro n
  unfold Statements.encodeS Statements.encodeU
  exact seqU_aux _ n n (by omega) (Nat.le_refl n)
