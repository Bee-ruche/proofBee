import Statements

open Statements

/-- A code is not empty. -/
theorem dur_length_pos {W : Nat} {code : List Nat} {n : Nat} (h : Bu W code n) : 0 < code.length := by
  cases h <;> simp

/-- The two rules of the grammar, read backwards. -/
theorem dur_inv {W b n : Nat} {c : List Nat} (h : Bu W (b :: c) n) :
    (b < 2 ^ 7 ∧ n = b ∧ c = []) ∨
      (2 ^ 7 ≤ b ∧ b < 2 ^ 8 ∧ ∃ m, Bu (W - 7) c m ∧ n = 2 ^ 7 * m + (b - 2 ^ 7)) := by
  cases h with
  | last h1 h2 => exact Or.inl ⟨h1, rfl, rfl⟩
  | more h1 h2 h3 h4 => exact Or.inr ⟨h2, h1, _, h4, rfl⟩

/-- A byte that goes on, before a code at the width of its own length. -/
theorem dur_more {b m : Nat} {c : List Nat} (h1 : b < 2 ^ 8) (h2 : 2 ^ 7 ≤ b) (h : Bu (7 * c.length) c m) :
    Bu (7 * (b :: c).length) (b :: c) (2 ^ 7 * m + (b - 2 ^ 7)) := by
  have hp := dur_length_pos h
  have hl : (b :: c).length = c.length + 1 := rfl
  have hw : 7 * (b :: c).length - 7 = 7 * c.length := by omega
  refine Bu.more h1 h2 (by omega) ?_
  rw [hw]
  exact h

/-- The bound on the value, carried to the rest. -/
theorem dur_bound {p m b n : Nat} (h : 2 ^ 7 * p ≤ n) (hb : b < 2 ^ 8) (hn : n = 2 ^ 7 * m + (b - 2 ^ 7)) :
    p ≤ m := by
  omega

/-- Every byte goes on, or a code is at the front. -/
theorem dur_front (bs : List Nat) (hb : ∀ b, b ∈ bs → b < 2 ^ 8) :
    (∀ b, b ∈ bs → 2 ^ 7 ≤ b) ∨
      ∃ (code rest : List Nat) (n : Nat), bs = code ++ rest ∧ Bu (7 * code.length) code n := by
  induction bs with
  | nil => exact Or.inl (fun b h => by cases h)
  | cons b t ih =>
    by_cases h7 : b < 2 ^ 7
    · exact Or.inr ⟨[b], t, b, rfl, Bu.last h7 h7⟩
    · have h7' : 2 ^ 7 ≤ b := Nat.le_of_not_lt h7
      rcases ih (fun x hx => hb x (List.mem_cons_of_mem _ hx)) with h | ⟨c, r, m, rfl, hc⟩
      · left
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact h7'
        · exact h x hx
      · exact Or.inr ⟨b :: c, r, _, rfl, dur_more (hb b List.mem_cons_self) h7' hc⟩

theorem _root_.Statements.decode_u_refusal.solution : type_of% @Statements.decode_u_refusal := by
  intro N bs hN hb
  induction bs generalizing N with
  | nil =>
    constructor
    · intro _
      exact Or.inl (fun b h => by cases h)
    · intro _
      rfl
  | cons b t ih =>
    have hb8 : b < 2 ^ 8 := hb b List.mem_cons_self
    have hbt : ∀ x, x ∈ t → x < 2 ^ 8 := fun x hx => hb x (List.mem_cons_of_mem _ hx)
    by_cases h7 : b < 2 ^ 7
    · -- the last byte: the code is this byte alone
      have hd : decodeU N (b :: t) = if b < 2 ^ N then some (b, t) else none := by
        simp only [decodeU, if_pos h7]
      rw [hd]
      constructor
      · intro h
        by_cases hbN : b < 2 ^ N
        · rw [if_pos hbN] at h
          cases h
        · exact Or.inr ⟨[b], t, b, rfl, Bu.last h7 h7, Or.inl (Nat.le_of_not_lt hbN)⟩
      · intro h
        rcases h with h | ⟨code, rest, n, he, hc, hor⟩
        · exact absurd (h b List.mem_cons_self) (Nat.not_le_of_lt h7)
        · cases code with
          | nil => exact absurd (dur_length_pos hc) (Nat.lt_irrefl 0)
          | cons x c =>
            have hx : b = x := (List.cons.inj he).1
            subst hx
            rcases dur_inv hc with ⟨_, hn, hnil⟩ | ⟨h1, _⟩
            · subst hn
              subst hnil
              rcases hor with h | h
              · exact if_neg (Nat.not_lt_of_le h)
              · have hl : [n].length = 1 := rfl
                omega
            · exact absurd h1 (Nat.not_le_of_lt h7)
    · have h7' : 2 ^ 7 ≤ b := Nat.le_of_not_lt h7
      by_cases hN7 : N > 7
      · -- a byte that goes on: both sides are carried to the rest, at the width N - 7
        have hd : decodeU N (b :: t) = none ↔ decodeU (N - 7) t = none := by
          simp only [decodeU, if_neg h7, if_pos (And.intro hb8 hN7)]
          cases decodeU (N - 7) t <;> simp
        have hp : 2 ^ N = 2 ^ 7 * 2 ^ (N - 7) := by
          rw [← Nat.pow_add]
          congr 1
          omega
        rw [hd, ih (N - 7) (by omega) hbt]
        constructor
        · intro h
          rcases h with h | ⟨c, r, m, he, hc, hor⟩
          · left
            intro x hx
            rcases List.mem_cons.1 hx with rfl | hx
            · exact h7'
            · exact h x hx
          · refine Or.inr ⟨b :: c, r, _, by rw [he]; rfl, dur_more hb8 h7' hc, ?_⟩
            have hl : (b :: c).length = c.length + 1 := rfl
            rcases hor with h | h
            · left
              rw [hp]
              exact Nat.le_trans (Nat.mul_le_mul_left _ h) (Nat.le_add_right _ _)
            · right
              omega
        · intro h
          rcases h with h | ⟨code, rest, n, he, hc, hor⟩
          · exact Or.inl (fun x hx => h x (List.mem_cons_of_mem _ hx))
          · cases code with
            | nil => exact absurd (dur_length_pos hc) (Nat.lt_irrefl 0)
            | cons x c =>
              have hx : b = x := (List.cons.inj he).1
              have ht : t = c ++ rest := (List.cons.inj he).2
              subst hx
              have hl : (b :: c).length = c.length + 1 := rfl
              rcases dur_inv hc with ⟨h1, _⟩ | ⟨_, _, m, hm, hn⟩
              · exact absurd h1 h7
              · have hw : 7 * (b :: c).length - 7 = 7 * c.length := by omega
                rw [hw] at hm
                refine Or.inr ⟨c, rest, m, ht, hm, ?_⟩
                rcases hor with h | h
                · left
                  rw [hp] at h
                  exact dur_bound h hb8 hn
                · right
                  omega
      · -- no room for a second byte: a code at the front, if any, is too long
        have hd : decodeU N (b :: t) = none := by
          simp only [decodeU, if_neg h7, if_neg (fun h : b < 2 ^ 8 ∧ N > 7 => hN7 h.2)]
        constructor
        · intro _
          rcases dur_front t hbt with h | ⟨c, r, m, he, hc⟩
          · left
            intro x hx
            rcases List.mem_cons.1 hx with rfl | hx
            · exact h7'
            · exact h x hx
          · refine Or.inr ⟨b :: c, r, _, by rw [he]; rfl, dur_more hb8 h7' hc, Or.inr ?_⟩
            have hl : (b :: c).length = c.length + 1 := rfl
            have hpos := dur_length_pos hc
            omega
        · intro _
          exact hd
