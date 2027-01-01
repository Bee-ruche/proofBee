import Statements

/-- The encoder's output is never empty, whatever the fuel. -/
theorem encodeUAux_length_pos (fuel n : Nat) : 0 < (Statements.encodeUAux fuel n).length := by
  cases fuel with
  | zero => simp [Statements.encodeUAux]
  | succ f =>
    unfold Statements.encodeUAux
    split <;> simp

/-- With enough fuel, `k + 1` bytes are enough exactly for the values of `7 * (k + 1)` bits. -/
theorem encodeUAux_length_iff (fuel : Nat) : ∀ n k : Nat, n ≤ fuel →
    ((Statements.encodeUAux fuel n).length ≤ k + 1 ↔ n < 2 ^ (7 * (k + 1))) := by
  induction fuel with
  | zero =>
    intro n k hn
    have hpos : 0 < 2 ^ (7 * (k + 1)) := Nat.pow_pos (by omega)
    simp only [Statements.encodeUAux, List.length_cons, List.length_nil]
    omega
  | succ f ih =>
    intro n k hn
    have hpow : 2 ^ (7 * (k + 1)) = 2 ^ (7 * k) * 128 := by
      rw [show 7 * (k + 1) = 7 * k + 7 from by omega, Nat.pow_add]
    have hpos : 0 < 2 ^ (7 * k) := Nat.pow_pos (by omega)
    rcases Nat.lt_or_ge n (2 ^ 7) with h | h
    focus
      have he : Statements.encodeUAux (f + 1) n = [n] := by
        rw [Statements.encodeUAux, if_pos h]
      rw [he, hpow]
      simp only [List.length_cons, List.length_nil]
      omega
    have he : Statements.encodeUAux (f + 1) n
        = (n % 2 ^ 7 + 2 ^ 7) :: Statements.encodeUAux f (n / 2 ^ 7) := by
      rw [Statements.encodeUAux, if_neg (Nat.not_lt.mpr h)]
    rw [he, List.length_cons]
    cases k with
    | zero =>
      have hl := encodeUAux_length_pos f (n / 2 ^ 7)
      omega
    | succ j =>
      have hi := ih (n / 2 ^ 7) j (by omega)
      rw [hpow]
      omega

theorem _root_.Statements.encode_u_length_iff.solution : type_of% @Statements.encode_u_length_iff := by
  intro n k hk
  cases k with
  | zero => omega
  | succ j => exact encodeUAux_length_iff n n j (Nat.le_refl n)
