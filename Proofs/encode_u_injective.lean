import Statements

/-- Reads the bytes of an encoding back in base `2 ^ 7`, the least significant first. -/
def readBack : List Nat → Nat
  | [] => 0
  | b :: bs => b % 2 ^ 7 + 2 ^ 7 * readBack bs

/-- With enough fuel, reading back what the encoder's loop writes gives the value. -/
theorem readBack_encodeUAux (fuel : Nat) :
    ∀ n : Nat, n ≤ fuel → readBack (Statements.encodeUAux fuel n) = n := by
  induction fuel with
  | zero =>
    intro n hn
    simp only [Statements.encodeUAux, readBack]
    omega
  | succ fuel ih =>
    intro n hn
    simp only [Statements.encodeUAux]
    split
    · simp only [readBack]
      omega
    · have h := ih (n / 2 ^ 7) (by omega)
      simp only [readBack, h]
      omega

theorem _root_.Statements.encode_u_injective.solution : type_of% @Statements.encode_u_injective := by
  intro a b h
  have ha := readBack_encodeUAux a a (Nat.le_refl a)
  have hb := readBack_encodeUAux b b (Nat.le_refl b)
  unfold Statements.encodeU at h
  rw [h] at ha
  exact ha.symm.trans hb
