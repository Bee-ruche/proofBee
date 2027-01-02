import Statements

open Statements

/-- A sum of equal terms is their number times one of them. -/
theorem euls_sum_const (f : Nat → Nat) (c : Nat) :
    ∀ m, (∀ i, i < m → f i = c) → ((List.range m).map f).sum = m * c := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro h
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h m (Nat.lt_succ_self m)
    rw [List.range_succ, List.map_append, List.sum_append, h1, Nat.succ_mul]
    simp [h2]

theorem euls_pow (k : Nat) : 2 ^ (7 * (k + 1)) = 2 ^ (7 * k) * 128 := by
  rw [Nat.mul_succ, Nat.pow_add]

/-- Below `2^7`, one byte, whatever the fuel. -/
theorem euls_one (f n : Nat) (h : n < 128) : (encodeUAux f n).length = 1 := by
  cases f with
  | zero => simp [encodeUAux]
  | succ f =>
    have h' : n < 2 ^ 7 := h
    simp [encodeUAux, h']

/-- From `2^(7 * (k + 1))` to `2^(7 * (k + 2)) - 1`, `k + 2` bytes, with enough fuel. -/
theorem euls_len : ∀ k f n, n ≤ f → 2 ^ (7 * (k + 1)) ≤ n → n < 2 ^ (7 * (k + 2)) →
    (encodeUAux f n).length = k + 2 := by
  intro k
  induction k with
  | zero =>
    intro f n hf h1 h2
    have h1' : 128 ≤ n := h1
    have h2' : n < 16384 := h2
    cases f with
    | zero => omega
    | succ f =>
      have hn : ¬ n < 2 ^ 7 := Nat.not_lt.mpr h1'
      have h3 := euls_one f (n / 2 ^ 7) (by omega)
      rw [encodeUAux, if_neg hn, List.length_cons, h3]
  | succ k ih =>
    intro f n hf h1 h2
    have e1 := euls_pow (k + 1)
    have e2 := euls_pow (k + 2)
    have hp : 0 < 2 ^ (7 * (k + 1)) := Nat.pow_pos (by decide)
    rw [e1] at h1
    rw [e2] at h2
    cases f with
    | zero => omega
    | succ f =>
      have hn : ¬ n < 2 ^ 7 := by omega
      have h3 := ih f (n / 2 ^ 7) (by omega) (by omega) (by omega)
      rw [encodeUAux, if_neg hn, List.length_cons, h3]

theorem _root_.Statements.encode_u_length_sum.solution : type_of% @Statements.encode_u_length_sum := by
  intro k
  induction k with
  | zero =>
    have h := euls_sum_const (fun n => (encodeU n).length) 1 (2 ^ (7 * (0 + 1)))
      (fun i hi => euls_one i i hi)
    rw [h]
    simp
  | succ k ih =>
    have e := euls_pow (k + 1)
    have hs : 2 ^ (7 * (k + 1 + 1)) = 2 ^ (7 * (k + 1)) + 127 * 2 ^ (7 * (k + 1)) := by omega
    have hc := euls_sum_const (fun i => (encodeU (2 ^ (7 * (k + 1)) + i)).length) (k + 2)
      (127 * 2 ^ (7 * (k + 1)))
      (fun i hi => euls_len k _ _ (Nat.le_refl _) (Nat.le_add_right _ _) (by
        have e' : 2 ^ (7 * (k + 2)) = 2 ^ (7 * (k + 1)) * 128 := e
        omega))
    have hr : ((List.range (2 ^ (7 * (k + 1 + 1)))).map (fun n => (encodeU n).length)).sum =
        ((List.range (2 ^ (7 * (k + 1)))).map (fun n => (encodeU n).length)).sum +
          127 * 2 ^ (7 * (k + 1)) * (k + 2) := by
      rw [hs, List.range_add, List.map_append, List.sum_append, List.map_map, ← hc]
      rfl
    have ht : ((List.range (k + 1)).map (fun j => 2 ^ (7 * (j + 1)))).sum =
        ((List.range k).map (fun j => 2 ^ (7 * (j + 1)))).sum + 2 ^ (7 * (k + 1)) := by
      rw [List.range_succ, List.map_append, List.sum_append]
      simp
    rw [hr, ht, e]
    generalize 2 ^ (7 * (k + 1)) = P at *
    have a1 : (k + 1) * P = k * P + P := Nat.succ_mul k P
    have a2 : 127 * P * (k + 2) = 127 * (k * P) + 254 * P := by
      rw [Nat.mul_add, Nat.mul_assoc, Nat.mul_comm P k]; omega
    have a3 : (k + 1 + 1) * (P * 128) = 128 * (k * P) + 256 * P := by
      rw [← Nat.mul_assoc, Nat.add_mul, Nat.add_mul]; omega
    omega
