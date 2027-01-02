import Statements

/-- The encodings of a `uN(N)`, for `q = (N - 1) / 7`: one byte, or a byte with its high bit set before an encoding
of a `uN(N - 7)`. -/
def buCodes : Nat → Nat → List (List Nat)
  | 0, N => (List.range (2 ^ N)).map (fun x => [x])
  | q + 1, N => (List.range 128).map (fun x => [x]) ++
      (List.range 128).flatMap (fun a => (buCodes q (N - 7)).map (fun l => (a + 128) :: l))

theorem buCodes_singles_nodup (k : Nat) : ((List.range k).map (fun x => [x])).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_map]
  refine List.Pairwise.imp ?_ List.pairwise_lt_range
  intro a b hab h
  injection h with h1 h2
  omega

theorem buCodes_nodup (q : Nat) : ∀ N, (buCodes q N).Nodup := by
  induction q with
  | zero => intro N; exact buCodes_singles_nodup _
  | succ q ih =>
    intro N
    unfold buCodes
    rw [List.nodup_append]
    refine ⟨buCodes_singles_nodup _, ?_, ?_⟩
    · unfold List.Nodup
      rw [List.pairwise_flatMap]
      constructor
      · intro a _
        rw [List.pairwise_map]
        refine List.Pairwise.imp ?_ (ih (N - 7))
        intro x y hxy h
        injection h with h1 h2
        exact hxy h2
      · refine List.Pairwise.imp ?_ List.pairwise_lt_range
        intro a b hab x hx y hy h
        rw [List.mem_map] at hx hy
        obtain ⟨l, _, rfl⟩ := hx
        obtain ⟨m, _, rfl⟩ := hy
        injection h with h1 h2
        omega
    · intro x hx y hy h
      rw [List.mem_map] at hx
      rw [List.mem_flatMap] at hy
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, _, hy⟩ := hy
      rw [List.mem_map] at hy
      obtain ⟨l, _, rfl⟩ := hy
      rw [List.mem_range] at ha
      injection h with h1 h2
      omega

theorem buCodes_mem (q : Nat) : ∀ N, (N - 1) / 7 = q → ∀ bs, bs ∈ buCodes q N ↔ ∃ n, Statements.Bu N bs n := by
  induction q with
  | zero =>
    intro N hN bs
    have hle : 2 ^ N ≤ 2 ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
    unfold buCodes
    rw [List.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [List.mem_range] at hx
      exact ⟨x, Statements.Bu.last (Nat.lt_of_lt_of_le hx hle) hx⟩
    · rintro ⟨n, h⟩
      cases h with
      | last h1 h2 => exact ⟨n, List.mem_range.2 h2, rfl⟩
      | more h1 h2 h3 h4 => omega
  | succ q ih =>
    intro N hN bs
    have hle : 2 ^ 7 ≤ 2 ^ N := Nat.pow_le_pow_right (by omega) (by omega)
    have ih' := ih (N - 7) (by omega)
    unfold buCodes
    rw [List.mem_append, List.mem_map, List.mem_flatMap]
    constructor
    · rintro (⟨x, hx, rfl⟩ | ⟨a, ha, h⟩)
      · rw [List.mem_range] at hx
        exact ⟨x, Statements.Bu.last hx (Nat.lt_of_lt_of_le hx hle)⟩
      · rw [List.mem_map] at h
        obtain ⟨l, hl, rfl⟩ := h
        rw [List.mem_range] at ha
        obtain ⟨m, hm⟩ := (ih' l).1 hl
        exact ⟨_, Statements.Bu.more (by omega) (by omega) (by omega) hm⟩
    · rintro ⟨n, h⟩
      cases h with
      | last h1 h2 => exact Or.inl ⟨n, List.mem_range.2 h1, rfl⟩
      | @more _ b m l h1 h2 h3 h4 =>
        refine Or.inr ⟨b - 128, List.mem_range.2 (by omega), ?_⟩
        rw [List.mem_map]
        refine ⟨l, (ih' l).2 ⟨m, h4⟩, ?_⟩
        have hb : b - 128 + 128 = b := by omega
        rw [hb]

theorem buCodes_sum_mul (f : Nat → Nat) (l : List Nat) :
    (l.map (fun j => 128 * f j)).sum = 128 * (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih, Nat.mul_add]

theorem buCodes_sum_const (c : Nat) (l : List Nat) : (l.map (fun _ => c)).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem buCodes_sum_succ (q : Nat) :
    ((List.range (q + 1)).map (fun j => 2 ^ (7 * (j + 1)))).sum =
      128 + 128 * ((List.range q).map (fun j => 2 ^ (7 * (j + 1)))).sum := by
  rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map, ← buCodes_sum_mul]
  have h : ((fun j => 2 ^ (7 * (j + 1))) ∘ Nat.succ) = (fun j => 128 * 2 ^ (7 * (j + 1))) := by
    funext j
    show 2 ^ (7 * (j + 1 + 1)) = 2 ^ 7 * 2 ^ (7 * (j + 1))
    rw [← Nat.pow_add]
    congr 1
    omega
  rw [h]

theorem buCodes_length (q : Nat) : ∀ N, (N - 1) / 7 = q →
    (buCodes q N).length = 2 ^ N + ((List.range q).map (fun j => 2 ^ (7 * (j + 1)))).sum := by
  induction q with
  | zero => intro N _; simp [buCodes]
  | succ q ih =>
    intro N hN
    have ih' := ih (N - 7) (by omega)
    have hp : 2 ^ N = 128 * 2 ^ (N - 7) := by
      show 2 ^ N = 2 ^ 7 * 2 ^ (N - 7)
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [buCodes_sum_succ, hp]
    unfold buCodes
    simp only [List.length_append, List.length_map, List.length_range, List.length_flatMap, buCodes_sum_const, ih']
    omega

theorem _root_.Statements.bu_count_all.solution : type_of% @Statements.bu_count_all := by
  intro N
  exact ⟨buCodes ((N - 1) / 7) N, buCodes_nodup _ N, buCodes_mem _ N rfl, buCodes_length _ N rfl⟩
