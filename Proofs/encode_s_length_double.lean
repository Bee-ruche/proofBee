import Statements

/-- The two loops emit as many bytes, for any fuels that cover their values, when `m` is `2 * n` or `2 * n + 1`. -/
theorem encode_s_length_double_aux : ∀ (f g n m : Nat), n ≤ f → m ≤ g → 2 * n ≤ m → m ≤ 2 * n + 1 →
    (Statements.encodeSAux f (n : Int)).length = (Statements.encodeUAux g m).length := by
  intro f
  induction f with
  | zero =>
    intro g n m hf hg h₁ h₂
    have hm : m < 2 ^ 7 := by omega
    cases g with
    | zero => rfl
    | succ g =>
      rw [Statements.encodeUAux, if_pos hm]
      rfl
  | succ f ih =>
    intro g n m hf hg h₁ h₂
    rcases Nat.lt_or_ge n (2 ^ 6) with h | h
    have hn : -2 ^ 6 ≤ (n : Int) ∧ (n : Int) < 2 ^ 6 := by omega
    have hm : m < 2 ^ 7 := by omega
    rw [Statements.encodeSAux, if_pos hn]
    cases g with
    | zero => rfl
    | succ g =>
      rw [Statements.encodeUAux, if_pos hm]
      rfl
    have hn : ¬(-2 ^ 6 ≤ (n : Int) ∧ (n : Int) < 2 ^ 6) := by omega
    have hm : ¬(m < 2 ^ 7) := by omega
    have hd : (n : Int) / 2 ^ 7 = ((n / 2 ^ 7 : Nat) : Int) := by omega
    cases g with
    | zero => omega
    | succ g =>
      rw [Statements.encodeSAux, if_neg hn, Statements.encodeUAux, if_neg hm, hd, List.length_cons, List.length_cons,
        ih g (n / 2 ^ 7) (m / 2 ^ 7) (by omega) (by omega) (by omega) (by omega)]

theorem _root_.Statements.encode_s_length_double.solution : type_of% @Statements.encode_s_length_double := by
  intro n
  exact encode_s_length_double_aux (n : Int).natAbs (2 * n) n (2 * n) (by omega) (by omega) (by omega) (by omega)
