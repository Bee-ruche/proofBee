import Statements

/-- One continuation byte taken off a signed encoding. -/
theorem bs_split_cons (N b : Nat) (bs : List Nat) (i : Int) (h₁ : 2 ^ 7 ≤ b) (h₂ : b < 2 ^ 8) (hN : 7 < N) :
    Statements.Bs N (b :: bs) i ↔
      Exists fun j : Int => Statements.Bs (N - 7) bs j ∧ i = (b : Int) % 2 ^ 7 + 2 ^ 7 * j := by
  have hb : (b : Int) % 2 ^ 7 = (b : Int) - 2 ^ 7 := by omega
  constructor
  focus
    intro h
    cases h
    all_goals first
      | (exfalso; omega)
      | exact ⟨_, by assumption, by omega⟩
  focus
    intro ⟨j, hj, hi⟩
    have e : i = 2 ^ 7 * j + ((b : Int) - 2 ^ 7) := by omega
    rw [e]
    exact Statements.Bs.more h₂ h₁ hN hj

theorem _root_.Statements.bs_split.solution : type_of% @Statements.bs_split := by
  intro N init
  induction init generalizing N with
  | nil =>
    intro bs i _ _
    constructor
    focus
      intro h
      exact ⟨i, h, rfl⟩
    focus
      intro ⟨j, hj, hi⟩
      rw [hi]
      exact hj
  | cons b init ih =>
    intro bs i hc room
    have hb := hc b (List.mem_cons_self ..)
    have hr : 7 * init.length + 7 < N := by
      rw [List.length_cons] at room
      omega
    have hw : N - 7 * (b :: init).length = N - 7 - 7 * init.length := by
      rw [List.length_cons]
      omega
    have ih' := fun k => ih (N - 7) bs k (fun c h => hc c (List.mem_cons_of_mem b h)) (by omega)
    rw [hw, List.cons_append, bs_split_cons N b (init ++ bs) i hb.left hb.right (by omega)]
    constructor
    focus
      intro ⟨k, hk, hi⟩
      have ⟨j, hj, e⟩ := (ih' k).mp hk
      exact ⟨j, hj, by rw [hi, e, List.foldr_cons]⟩
    focus
      intro ⟨j, hj, hi⟩
      exact ⟨_, (ih' _).mpr ⟨j, hj, rfl⟩, by rw [hi, List.foldr_cons]⟩
