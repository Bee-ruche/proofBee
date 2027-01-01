import Statements

/-- The encoder's loop, given enough fuel, writes at least one byte, and its bytes have room for the value. -/
theorem encodeUAux_room (fuel : Nat) : ∀ n : Nat, n ≤ fuel →
    1 ≤ (Statements.encodeUAux fuel n).length ∧ n < 2 ^ (7 * (Statements.encodeUAux fuel n).length) := by
  induction fuel with
  | zero =>
    intro n hn
    have h0 : n = 0 := by omega
    subst h0
    simp [Statements.encodeUAux]
  | succ fuel ih =>
    intro n hn
    unfold Statements.encodeUAux
    split
    next h => exact ⟨Nat.le_refl 1, h⟩
    next h =>
      have hr := (ih (n / 2 ^ 7) (by omega)).right
      rw [List.length_cons]
      refine ⟨by omega, ?_⟩
      rw [Nat.mul_succ, Nat.pow_add]
      omega

/-- A value below `2^N` that fits `7 * (k + 1)` bits has an encoding of `k + 1` bytes, when the width allows them. -/
theorem bu_of_room (k : Nat) : ∀ N n : Nat, n < 2 ^ N → n < 2 ^ (7 * (k + 1)) → k + 1 ≤ (N + 6) / 7 →
    ∃ bs, bs.length = k + 1 ∧ Statements.Bu N bs n := by
  induction k with
  | zero =>
    intro N n hN hk _
    exact ⟨[n], rfl, Statements.Bu.last hk hN⟩
  | succ k ih =>
    intro N n hN hk hl
    have hN7 : N > 7 := by omega
    have e : N = (N - 7) + 7 := by omega
    have h1 : n / 2 ^ 7 < 2 ^ (N - 7) := by
      rw [e, Nat.pow_add] at hN
      omega
    have h2 : n / 2 ^ 7 < 2 ^ (7 * (k + 1)) := by
      rw [Nat.mul_succ, Nat.pow_add] at hk
      omega
    obtain ⟨bs, hlen, hbs⟩ := ih (N - 7) (n / 2 ^ 7) h1 h2 (by omega)
    have hb := Statements.Bu.more (n := n % 2 ^ 7 + 2 ^ 7) (by omega) (by omega) hN7 hbs
    have hv : 2 ^ 7 * (n / 2 ^ 7) + (n % 2 ^ 7 + 2 ^ 7 - 2 ^ 7) = n := by omega
    rw [hv] at hb
    exact ⟨(n % 2 ^ 7 + 2 ^ 7) :: bs, by rw [List.length_cons, hlen], hb⟩

theorem _root_.Statements.bu_every_length.solution : type_of% @Statements.bu_every_length := by
  intro N n k hn h₁ h₂
  have hr := encodeUAux_room n n (Nat.le_refl n)
  unfold Statements.encodeU at h₁
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact bu_of_room j N n hn
    (Nat.lt_of_lt_of_le hr.right (Nat.pow_le_pow_right (by omega) (by omega))) h₂
