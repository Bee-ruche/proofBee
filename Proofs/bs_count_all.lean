import Statements

/-- The encodings of an `sN(N)`, for `q = (N - 1) / 7`: one byte (up to width 7, the `2 ^ (N - 1)` lowest and the
`2 ^ (N - 1)` highest below 128), or a byte with its high bit set before an encoding of an `sN(N - 7)`. -/
def bsCodes : Nat → Nat → List (List Nat)
  | 0, N => (List.range (2 ^ (N - 1))).map (fun x => [x]) ++
      (List.range (2 ^ (N - 1))).map (fun x => [x + (128 - 2 ^ (N - 1))])
  | q + 1, N => (List.range 128).map (fun x => [x]) ++
      (List.range 128).flatMap (fun a => (bsCodes q (N - 7)).map (fun l => (a + 128) :: l))

theorem bsCodes_singles_nodup (k : Nat) : ((List.range k).map (fun x => [x])).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_map]
  refine List.Pairwise.imp ?_ List.pairwise_lt_range
  intro a b hab h
  injection h with h1 h2
  omega

theorem bsCodes_pow_le (N : Nat) (h : (N - 1) / 7 = 0) : 2 ^ (N - 1) ≤ 64 := by
  show 2 ^ (N - 1) ≤ 2 ^ 6
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem bsCodes_nodup (q : Nat) : ∀ N, (N - 1) / 7 = q → (bsCodes q N).Nodup := by
  induction q with
  | zero =>
    intro N hN
    have hle := bsCodes_pow_le N hN
    unfold bsCodes
    rw [List.nodup_append]
    refine ⟨bsCodes_singles_nodup _, ?_, ?_⟩
    · unfold List.Nodup
      rw [List.pairwise_map]
      refine List.Pairwise.imp ?_ List.pairwise_lt_range
      intro a b hab h
      injection h with h1 h2
      omega
    · intro x hx y hy h
      rw [List.mem_map] at hx hy
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, _, rfl⟩ := hy
      rw [List.mem_range] at ha
      injection h with h1 h2
      omega
  | succ q ih =>
    intro N hN
    unfold bsCodes
    rw [List.nodup_append]
    refine ⟨bsCodes_singles_nodup _, ?_, ?_⟩
    · unfold List.Nodup
      rw [List.pairwise_flatMap]
      constructor
      · intro a _
        rw [List.pairwise_map]
        refine List.Pairwise.imp ?_ (ih (N - 7) (by omega))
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

theorem bsCodes_mem (q : Nat) : ∀ N, (N - 1) / 7 = q → ∀ bs, bs ∈ bsCodes q N ↔ ∃ i, Statements.Bs N bs i := by
  induction q with
  | zero =>
    intro N hN bs
    have hle := bsCodes_pow_le N hN
    have hc : ((2 ^ (N - 1) : Nat) : Int) = 2 ^ (N - 1) := by simp
    unfold bsCodes
    rw [List.mem_append, List.mem_map, List.mem_map]
    constructor
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · rw [List.mem_range] at hx
        exact ⟨_, Statements.Bs.pos (by omega) hx⟩
      · rw [List.mem_range] at hx
        exact ⟨_, Statements.Bs.neg (by omega) (by omega) (by omega)⟩
    · rintro ⟨i, h⟩
      cases h with
      | pos h1 h2 => exact Or.inl ⟨_, List.mem_range.2 h2, rfl⟩
      | @neg _ n h1 h2 h3 =>
        refine Or.inr ⟨n - (128 - 2 ^ (N - 1)), List.mem_range.2 (by omega), ?_⟩
        have hn : n - (128 - 2 ^ (N - 1)) + (128 - 2 ^ (N - 1)) = n := by omega
        rw [hn]
      | more h1 h2 h3 h4 => omega
  | succ q ih =>
    intro N hN bs
    have hle : 2 ^ 6 ≤ 2 ^ (N - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hc : ((2 ^ (N - 1) : Nat) : Int) = 2 ^ (N - 1) := by simp
    have ih' := ih (N - 7) (by omega)
    unfold bsCodes
    rw [List.mem_append, List.mem_map, List.mem_flatMap]
    constructor
    · rintro (⟨x, hx, rfl⟩ | ⟨a, ha, h⟩)
      · rw [List.mem_range] at hx
        by_cases h6 : x < 2 ^ 6
        · exact ⟨_, Statements.Bs.pos h6 (Nat.lt_of_lt_of_le h6 hle)⟩
        · exact ⟨_, Statements.Bs.neg (by omega) hx (by omega)⟩
      · rw [List.mem_map] at h
        obtain ⟨l, hl, rfl⟩ := h
        rw [List.mem_range] at ha
        obtain ⟨m, hm⟩ := (ih' l).1 hl
        exact ⟨_, Statements.Bs.more (by omega) (by omega) (by omega) hm⟩
    · rintro ⟨i, h⟩
      cases h with
      | pos h1 h2 => exact Or.inl ⟨_, List.mem_range.2 (by omega), rfl⟩
      | neg h1 h2 h3 => exact Or.inl ⟨_, List.mem_range.2 h2, rfl⟩
      | @more _ b l m h1 h2 h3 h4 =>
        refine Or.inr ⟨b - 128, List.mem_range.2 (by omega), ?_⟩
        rw [List.mem_map]
        refine ⟨l, (ih' l).2 ⟨m, h4⟩, ?_⟩
        have hb : b - 128 + 128 = b := by omega
        rw [hb]

theorem bsCodes_sum_mul (f : Nat → Nat) (l : List Nat) :
    (l.map (fun j => 128 * f j)).sum = 128 * (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih, Nat.mul_add]

theorem bsCodes_sum_const (c : Nat) (l : List Nat) : (l.map (fun _ => c)).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem bsCodes_sum_succ (q : Nat) :
    ((List.range (q + 1)).map (fun j => 2 ^ (7 * (j + 1)))).sum =
      128 + 128 * ((List.range q).map (fun j => 2 ^ (7 * (j + 1)))).sum := by
  rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map, ← bsCodes_sum_mul]
  have h : ((fun j => 2 ^ (7 * (j + 1))) ∘ Nat.succ) = (fun j => 128 * 2 ^ (7 * (j + 1))) := by
    funext j
    show 2 ^ (7 * (j + 1 + 1)) = 2 ^ 7 * 2 ^ (7 * (j + 1))
    rw [← Nat.pow_add]
    congr 1
    omega
  rw [h]

theorem bsCodes_length (q : Nat) : ∀ N, 0 < N → (N - 1) / 7 = q →
    (bsCodes q N).length = 2 ^ N + ((List.range q).map (fun j => 2 ^ (7 * (j + 1)))).sum := by
  induction q with
  | zero =>
    intro N h0 _
    have hp : 2 ^ N = 2 ^ (N - 1) * 2 := by
      rw [← Nat.pow_succ]
      congr 1
      omega
    simp only [bsCodes, List.length_append, List.length_map, List.length_range, List.range_zero, List.map_nil,
      List.sum_nil]
    omega
  | succ q ih =>
    intro N _ hN
    have ih' := ih (N - 7) (by omega) (by omega)
    have hp : 2 ^ N = 128 * 2 ^ (N - 7) := by
      show 2 ^ N = 2 ^ 7 * 2 ^ (N - 7)
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [bsCodes_sum_succ, hp]
    unfold bsCodes
    simp only [List.length_append, List.length_map, List.length_range, List.length_flatMap, bsCodes_sum_const, ih']
    omega

theorem _root_.Statements.bs_count_all.solution : type_of% @Statements.bs_count_all := by
  intro N hN
  exact ⟨bsCodes ((N - 1) / 7) N, bsCodes_nodup _ N rfl, bsCodes_mem _ N rfl, bsCodes_length _ N hN rfl⟩
