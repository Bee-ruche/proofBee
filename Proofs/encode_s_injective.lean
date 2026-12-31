import Statements

/-- Reads the bytes of a signed encoding back: the last byte (below 2^7) as a signed one, the others as seven bits. -/
def readBack : List Nat → Int
  | [] => 0
  | n :: rest =>
    if n < 64 then (n : Int)
    else if n < 128 then (n : Int) - 128
    else 128 * readBack rest + ((n : Int) - 128)

/-- The encoder's loop is read back to its value, for any fuel of at least the value's absolute value. -/
theorem readBack_encodeSAux (fuel : Nat) :
    ∀ i : Int, i.natAbs ≤ fuel → readBack (Statements.encodeSAux fuel i) = i := by
  induction fuel with
  | zero =>
    intro i hi
    have h0 : i = 0 := by omega
    subst h0
    decide
  | succ fuel ih =>
    intro i hi
    unfold Statements.encodeSAux
    by_cases hr : -2 ^ 6 ≤ i ∧ i < 2 ^ 6
    · rw [if_pos hr]
      unfold readBack
      split
      · omega
      · split <;> omega
    · rw [if_neg hr]
      have hq := ih (i / 2 ^ 7) (by omega)
      unfold readBack
      rw [hq, if_neg (by omega), if_neg (by omega)]
      omega

theorem _root_.Statements.encode_s_injective.solution : type_of% @Statements.encode_s_injective := by
  intro i j h
  have hi := readBack_encodeSAux i.natAbs i (Nat.le_refl _)
  have hj := readBack_encodeSAux j.natAbs j (Nat.le_refl _)
  unfold Statements.encodeS at h
  rw [h] at hi
  exact hi.symm.trans hj
