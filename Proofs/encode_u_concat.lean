import Statements

open Statements

/-- Any two fuels of at least `n` give the same encoding of `n`. -/
theorem encodeUAux_fuel (f : Nat) : ∀ g n : Nat, n ≤ f → n ≤ g → encodeUAux f n = encodeUAux g n := by
  induction f with
  | zero =>
    intro g n hf _
    have h0 : n = 0 := by omega
    subst h0
    cases g with
    | zero => rfl
    | succ g => simp [encodeUAux]
  | succ f ih =>
    intro g n hf hg
    cases g with
    | zero =>
      have h0 : n = 0 := by omega
      subst h0
      simp [encodeUAux]
    | succ g =>
      by_cases h : n < 2 ^ 7
      · simp only [encodeUAux, if_pos h]
      · simp only [encodeUAux, if_neg h]
        rw [ih g (n / 2 ^ 7) (by omega) (by omega)]

/-- One step of the encoder, free of its fuel. -/
theorem encodeU_step (n : Nat) (h : 2 ^ 7 ≤ n) :
    encodeU n = (n % 2 ^ 7 + 2 ^ 7) :: encodeU (n / 2 ^ 7) := by
  have h' : ¬ n < 2 ^ 7 := by omega
  have e : encodeU n = encodeUAux (n + 1) n := encodeUAux_fuel n (n + 1) n (by omega) (by omega)
  rw [e]
  simp only [encodeUAux, if_neg h']
  rw [encodeUAux_fuel n (n / 2 ^ 7) (n / 2 ^ 7) (by omega) (by omega)]
  rfl

theorem encodeU_concat_aux (b : Nat) (hb : 0 < b) (k : Nat) : ∀ a : Nat, a < 2 ^ (7 * k) →
    encodeU (a + 2 ^ (7 * k) * b) =
      (List.range k).map (fun j => a / 2 ^ (7 * j) % 2 ^ 7 + 2 ^ 7) ++ encodeU b := by
  induction k with
  | zero =>
    intro a ha
    have h0 : a = 0 := by simpa using ha
    subst h0
    simp
  | succ k ih =>
    intro a ha
    have hp : 2 ^ (7 * (k + 1)) = 2 ^ 7 * 2 ^ (7 * k) := by rw [← Nat.pow_add]; congr 1; omega
    rw [hp] at ha
    have hpos : 0 < 2 ^ (7 * k) * b := Nat.mul_pos (Nat.pow_pos (by omega)) hb
    have hs := ih (a / 2 ^ 7) (by omega)
    rw [hp, Nat.mul_assoc, encodeU_step _ (by omega)]
    have hm : (a + 2 ^ 7 * (2 ^ (7 * k) * b)) % 2 ^ 7 = a % 2 ^ 7 := by omega
    have hd : (a + 2 ^ 7 * (2 ^ (7 * k) * b)) / 2 ^ 7 = a / 2 ^ 7 + 2 ^ (7 * k) * b := by omega
    have hj : ∀ j : Nat, a / 2 ^ (7 * (j + 1)) = a / 2 ^ 7 / 2 ^ (7 * j) := by
      intro j
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
      congr 2
      omega
    rw [hm, hd, hs, List.range_succ_eq_map]
    simp [hj, Function.comp_def]

theorem _root_.Statements.encode_u_concat.solution : type_of% @Statements.encode_u_concat := by
  intro a b k ha hb
  exact encodeU_concat_aux b hb k a ha
