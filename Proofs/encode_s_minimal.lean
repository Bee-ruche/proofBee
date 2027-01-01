import Statements

/-- A first byte followed by others is read by the grammar's third rule. -/
theorem encode_s_minimal_cons (N a : Nat) (t : List Nat) (i : Int) (ht : t ≠ [])
    (h : Statements.Bs N (a :: t) i) :
    ∃ j : Int, i = 2 ^ 7 * j + ((a : Int) - 2 ^ 7) ∧ a < 2 ^ 8 ∧ 2 ^ 7 ≤ a ∧ Statements.Bs (N - 7) t j := by
  cases h with
  | pos _ _ => exact absurd rfl ht
  | neg _ _ _ => exact absurd rfl ht
  | more h₁ h₂ _ h₄ => exact ⟨_, rfl, h₁, h₂, h₄⟩

/-- A single byte is a signed value of seven bits. -/
theorem encode_s_minimal_one (N l : Nat) (i : Int) (h : Statements.Bs N [l] i) :
    (l < 2 ^ 6 ∧ i = (l : Int)) ∨ (2 ^ 6 ≤ l ∧ l < 2 ^ 7 ∧ i = (l : Int) - 2 ^ 7) := by
  cases h with
  | pos h₁ _ => exact Or.inl ⟨h₁, rfl⟩
  | neg h₁ h₂ _ => exact Or.inr ⟨h₁, h₂, rfl⟩
  | more _ _ _ h₄ => cases h₄

/-- A value of seven signed bits is written on one byte, whatever the fuel. -/
theorem encode_s_minimal_short (fuel : Nat) (i : Int) (h : -2 ^ 6 ≤ i ∧ i < 2 ^ 6) :
    Statements.encodeSAux fuel i = [(i % 2 ^ 7).toNat] := by
  cases fuel with
  | zero => rfl
  | succ f =>
    unfold Statements.encodeSAux
    rw [if_pos h]

/-- Any other value, with fuel enough, is written as its low seven bits, then the rest. -/
theorem encode_s_minimal_long (fuel a : Nat) (i j : Int) (hf : i.natAbs ≤ fuel)
    (h : ¬ (-2 ^ 6 ≤ i ∧ i < 2 ^ 6)) (e : i = 2 ^ 7 * j + ((a : Int) - 2 ^ 7))
    (h₁ : a < 2 ^ 8) (h₂ : 2 ^ 7 ≤ a) :
    ∃ f : Nat, j.natAbs ≤ f ∧ Statements.encodeSAux fuel i = a :: Statements.encodeSAux f j := by
  cases fuel with
  | zero => omega
  | succ f =>
    refine ⟨f, by omega, ?_⟩
    have q : i / 2 ^ 7 = j := by omega
    have r : (i % 2 ^ 7).toNat + 2 ^ 7 = a := by omega
    rw [Statements.encodeSAux, if_neg h, q, r]

/-- The statement for any fuel that bounds the value, with what the induction needs besides: when the last byte repeats
no sign, the value does not fit seven signed bits. -/
theorem encode_s_minimal_aux (b last : Nat) (init : List Nat) :
    ∀ (N : Nat) (i : Int) (fuel : Nat), Statements.Bs N (init ++ [b, last]) i → i.natAbs ≤ fuel →
      (init ++ [b, last] = Statements.encodeSAux fuel i ↔
        ¬ (last = 0x00 ∧ b % 2 ^ 7 < 2 ^ 6) ∧ ¬ (last = 0x7F ∧ 2 ^ 6 ≤ b % 2 ^ 7)) ∧
      (¬ (last = 0x00 ∧ b % 2 ^ 7 < 2 ^ 6) ∧ ¬ (last = 0x7F ∧ 2 ^ 6 ≤ b % 2 ^ 7) →
        ¬ (-2 ^ 6 ≤ i ∧ i < 2 ^ 6)) := by
  induction init with
  | nil =>
    intro N i fuel h hf
    obtain ⟨j, e, h₁, h₂, hj⟩ := encode_s_minimal_cons N b [last] i (by simp) h
    have hl := encode_s_minimal_one _ _ _ hj
    have out : ¬ (last = 0x00 ∧ b % 2 ^ 7 < 2 ^ 6) ∧ ¬ (last = 0x7F ∧ 2 ^ 6 ≤ b % 2 ^ 7) →
        ¬ (-2 ^ 6 ≤ i ∧ i < 2 ^ 6) := by omega
    refine ⟨?_, out⟩
    by_cases s : -2 ^ 6 ≤ i ∧ i < 2 ^ 6
    · rw [encode_s_minimal_short fuel i s]
      exact ⟨fun g => by simp at g, fun g => absurd s (out g)⟩
    · obtain ⟨f, _, r⟩ := encode_s_minimal_long fuel b i j hf s e h₁ h₂
      have t : (j % 2 ^ 7).toNat = last := by omega
      rw [r, encode_s_minimal_short f j (by omega), t]
      exact ⟨fun _ => by omega, fun _ => rfl⟩
  | cons a init ih =>
    intro N i fuel h hf
    obtain ⟨j, e, h₁, h₂, hj⟩ := encode_s_minimal_cons N a (init ++ [b, last]) i (by simp) h
    have out : ¬ (last = 0x00 ∧ b % 2 ^ 7 < 2 ^ 6) ∧ ¬ (last = 0x7F ∧ 2 ^ 6 ≤ b % 2 ^ 7) →
        ¬ (-2 ^ 6 ≤ i ∧ i < 2 ^ 6) := by
      intro g
      have o := (ih (N - 7) j j.natAbs hj (Nat.le_refl _)).2 g
      omega
    refine ⟨?_, out⟩
    by_cases s : -2 ^ 6 ≤ i ∧ i < 2 ^ 6
    · rw [encode_s_minimal_short fuel i s]
      exact ⟨fun g => by simp at g, fun g => absurd s (out g)⟩
    · obtain ⟨f, hf', r⟩ := encode_s_minimal_long fuel a i j hf s e h₁ h₂
      have k := (ih (N - 7) j f hj hf').1
      rw [r, List.cons_append]
      exact ⟨fun g => k.1 (List.cons.inj g).2, fun g => congrArg (List.cons a) (k.2 g)⟩

theorem _root_.Statements.encode_s_minimal.solution : type_of% @Statements.encode_s_minimal := by
  intro N init b last i h
  exact (encode_s_minimal_aux b last init N i i.natAbs h (Nat.le_refl _)).1
