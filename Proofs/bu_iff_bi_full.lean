import Statements

/-- `n` is the unsigned representative of `i` at the width `N`, said without `toNat`. -/
def FullRep (N : Nat) (i : Int) (n : Nat) : Prop :=
  (0 ≤ i ∧ (n : Int) = i) ∨ (i < 0 ∧ (n : Int) = i + 2 ^ N)

theorem fullRep_invSigned {N : Nat} {i : Int} {n : Nat} (h : FullRep N i n) :
    n = Statements.invSigned N i := by
  unfold Statements.invSigned
  rcases h with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · rw [if_pos h₀]
    omega
  · rw [if_neg (by omega), ← h₁]
    rfl

/-- One more low byte `b` put before both values keeps them representatives of each other. -/
theorem fullRep_more {N b m : Nat} {i : Int} (hb : b < 2 ^ 8) (hb' : b ≥ 2 ^ 7) (hN : N > 7)
    (h : FullRep (N - 7) i m) :
    FullRep N (2 ^ 7 * i + ((b : Int) - 2 ^ 7)) (2 ^ 7 * m + (b - 2 ^ 7)) := by
  have hp : (2 : Int) ^ N = 128 * 2 ^ (N - 7) := by
    have e : N = (N - 7) + 7 := by omega
    have q : (2 : Int) ^ ((N - 7) + 7) = 2 ^ (N - 7) * 2 ^ 7 := Int.pow_add 2 (N - 7) 7
    rw [← e] at q
    rw [q, Int.mul_comm]
    rfl
  unfold FullRep at h
  unfold FullRep
  rw [hp]
  generalize (2 : Int) ^ (N - 7) = p at *
  omega

theorem bi_rep_of_bu {N : Nat} {bs : List Nat} {n : Nat} (h : Statements.Bu N bs n) :
    N = 7 * bs.length → ∃ i : Int, Statements.Bs N bs i ∧ FullRep N i n := by
  induction h with
  | @last N n h₁ h₂ =>
    intro hN
    have hN' : N = 7 := by simpa using hN
    subst hN'
    by_cases hs : n < 2 ^ 6
    · exact ⟨(n : Int), .pos hs hs, Or.inl ⟨by omega, rfl⟩⟩
    · exact ⟨(n : Int) - 2 ^ 7, .neg (by omega) h₁ (by omega), Or.inr ⟨by omega, by omega⟩⟩
  | @more N b m bs h₁ h₂ h₃ _ ih =>
    intro hN
    rw [List.length_cons] at hN
    obtain ⟨i, hi, hr⟩ := ih (by omega)
    exact ⟨_, .more h₁ h₂ h₃ hi, fullRep_more h₁ h₂ h₃ hr⟩

theorem bu_rep_of_bs {N : Nat} {bs : List Nat} {i : Int} (h : Statements.Bs N bs i) :
    N = 7 * bs.length → ∃ n : Nat, Statements.Bu N bs n ∧ FullRep N i n := by
  induction h with
  | @pos N n h₁ h₂ =>
    intro hN
    have hN' : N = 7 := by simpa using hN
    subst hN'
    exact ⟨n, .last (by omega) (by omega), Or.inl ⟨by omega, rfl⟩⟩
  | @neg N n h₁ h₂ h₃ =>
    intro hN
    have hN' : N = 7 := by simpa using hN
    subst hN'
    exact ⟨n, .last h₂ h₂, Or.inr ⟨by omega, by omega⟩⟩
  | @more N b bs i h₁ h₂ h₃ _ ih =>
    intro hN
    rw [List.length_cons] at hN
    obtain ⟨m, hm, hr⟩ := ih (by omega)
    exact ⟨_, .more h₁ h₂ h₃ hm, fullRep_more h₁ h₂ h₃ hr⟩

theorem _root_.Statements.bu_iff_bi_full.solution : type_of% @Statements.bu_iff_bi_full := by
  intro bs n
  constructor
  · intro h
    obtain ⟨i, hi, hr⟩ := bi_rep_of_bu h rfl
    exact ⟨i, hi, fullRep_invSigned hr⟩
  · intro h
    obtain ⟨i, hi, hn⟩ := h
    obtain ⟨m, hm, hr⟩ := bu_rep_of_bs hi rfl
    rw [hn, ← fullRep_invSigned hr]
    exact hm
