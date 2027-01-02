import Statements

/-!
# proofBee: the statements' hypotheses are satisfiable

`docs/proof-judge.md` of the hive, section 6: a statement « for all these, these hypotheses imply the conclusion » is
only worth proving if its hypotheses can hold together; otherwise anything would follow from them. For each statement of
`Statements.lean` that has hypotheses, the theorem `Witnesses.<name>` below shows values that meet them all, with no
`sorry` and no statement's proof used. The values are chosen not to be degenerate: multi-byte encodings, widths of 32,
33 and 64 bits, negative values where the statement is about signed integers.

Statements with no hypotheses need none: `bu8_examples`, `bu8_malformed`, `bs16_examples`, `bs8_malformed`,
`bi16_example`, `decode_examples`, `decode_u_correct`, `decode_s_correct`, `decode_u_none`, `decode_s_none`,
`bu_iff_bytes`, `bs_iff_bytes` (the last six are equivalences that hold for all values), `encode_s_length_double`,
`encode_s_complement`, `encode_u_length_log2`, `encode_s_length_log2` (equalities that hold for all values), and fourteen of the twenty warm-up lemmas (at the end of
this file).
-/

namespace Witnesses
open Statements

/-- 0xE5 0x8E 0x26 encodes 624485 as a u32. -/
theorem u32_624485 : Bu 32 [0xE5, 0x8E, 0x26] 624485 := by
  have h := Bu.more (N := 32) (n := 0xE5) (by decide) (by decide) (by decide)
    (Bu.more (N := 25) (n := 0x8E) (by decide) (by decide) (by decide)
      (Bu.last (N := 18) (n := 0x26) (by decide) (by decide)))
  simpa using h

/-- 0xC0 0xBB 0x78 encodes -123456 as an s64. -/
theorem s64_minus_123456 : Bs 64 [0xC0, 0xBB, 0x78] (-123456) := by
  have h := Bs.more (N := 64) (n := 0xC0) (i := -965) (by decide) (by decide) (by decide)
    (Bs.more (N := 57) (n := 0xBB) (i := -8) (by decide) (by decide) (by decide)
      (Bs.neg (N := 50) (n := 0x78) (by decide) (by decide) (by decide)))
  simpa using h

theorem bu_bytes : ∃ (N : Nat) (bs : List Nat) (n : Nat), Bu N bs n := ⟨32, _, _, u32_624485⟩

theorem bu_value_lt : ∃ (N : Nat) (bs : List Nat) (n : Nat), Bu N bs n := ⟨32, _, _, u32_624485⟩

theorem bu_length : ∃ (N : Nat) (bs : List Nat) (n : Nat), 0 < N ∧ Bu N bs n := ⟨32, _, _, by decide, u32_624485⟩

theorem bu_unique : ∃ (N : Nat) (bs : List Nat) (n m : Nat), Bu N bs n ∧ Bu N bs m :=
  ⟨32, _, _, _, u32_624485, u32_624485⟩

theorem bu_widen : ∃ (N M : Nat) (bs : List Nat) (n : Nat), Bu N bs n ∧ N ≤ M :=
  ⟨32, 64, _, _, u32_624485, by decide⟩

theorem bs_value_range : ∃ (N : Nat) (bs : List Nat) (i : Int), Bs N bs i := ⟨64, _, _, s64_minus_123456⟩

theorem bs_length : ∃ (N : Nat) (bs : List Nat) (i : Int), 0 < N ∧ Bs N bs i := ⟨64, _, _, by decide, s64_minus_123456⟩

theorem bs_widen : ∃ (N M : Nat) (bs : List Nat) (i : Int), Bs N bs i ∧ N ≤ M :=
  ⟨33, 64, [0xC0, 0xBB, 0x78], -123456, by
    have h := Bs.more (N := 33) (n := 0xC0) (i := -965) (by decide) (by decide) (by decide)
      (Bs.more (N := 26) (n := 0xBB) (i := -8) (by decide) (by decide) (by decide)
        (Bs.neg (N := 19) (n := 0x78) (by decide) (by decide) (by decide)))
    simpa using h,
    by decide⟩

theorem bi_value_lt : ∃ (N : Nat) (bs : List Nat) (n : Nat), Bi N bs n :=
  ⟨64, _, 2 ^ 64 - 123456, -123456, s64_minus_123456, by decide⟩

theorem encode_u_valid : ∃ (N n : Nat), n < 2 ^ N := ⟨32, 624485, by decide⟩

theorem encode_u_shortest : ∃ (N : Nat) (bs : List Nat) (n : Nat), Bu N bs n :=
  ⟨8, [0x83, 0x00], 3, Bu.more (N := 8) (m := 0) (by decide) (by decide) (by decide) (Bu.last (by decide) (by decide))⟩

theorem encode_s_valid : ∃ (N : Nat) (i : Int), 0 < N ∧ -2 ^ (N - 1) ≤ i ∧ i < 2 ^ (N - 1) :=
  ⟨64, -123456, by decide, by decide, by decide⟩

/-! The warm-up lemmas (from `biaphotoparis/lemmesBee`, commit f0b3edb): values that meet the hypotheses of the six
that have some, not degenerate (no zero divisor, no modulus 1). The other fourteen have none. -/

/-- 3 divides 12 (and c is any number). -/
theorem dvd_mul_of_dvd : ∃ a b c : Nat, a ∣ b := ⟨3, 12, 5, ⟨4, rfl⟩⟩

/-- 3 divides 12, and 12 divides 36. -/
theorem dvd_trans_nat : ∃ a b c : Nat, a ∣ b ∧ b ∣ c := ⟨3, 12, 36, ⟨4, rfl⟩, ⟨3, rfl⟩⟩

/-- 3 divides 12 and 3 divides 21. -/
theorem dvd_add_nat : ∃ a b c : Nat, a ∣ b ∧ a ∣ c := ⟨3, 12, 21, ⟨4, rfl⟩, ⟨7, rfl⟩⟩

/-- 17 and 5 have the same remainder modulo 6 (and c is any number). -/
theorem mod_add_congr : ∃ a b c n : Nat, a % n = b % n := ⟨17, 5, 2, 6, by decide⟩

/-- 17 and 5 have the same remainder modulo 6 (and c is any number). -/
theorem mod_mul_congr : ∃ a b c n : Nat, a % n = b % n := ⟨17, 5, 2, 6, by decide⟩

/-- 7 is odd. -/
theorem odd_sq_mod_eight : ∃ n : Nat, n % 2 = 1 := ⟨7, by decide⟩

/-! The further facts of the encodings, the decoders and `$inv_signed_`: all fifteen have hypotheses. Where the
conclusion forces two of the values to be equal (`bs_prefix_free`'s empty rest, an injection's two arguments), the
witness shows the other values are not degenerate. -/

/-- 624485 again, its value as a `uN(64)`. -/
theorem u64_624485 : Bu 64 [0xE5, 0x8E, 0x26] 624485 := by
  have h := Bu.more (N := 64) (n := 0xE5) (by decide) (by decide) (by decide)
    (Bu.more (N := 57) (n := 0x8E) (by decide) (by decide) (by decide)
      (Bu.last (N := 50) (n := 0x26) (by decide) (by decide)))
  simpa using h

/-- -123456 again, as an `sN(33)`. -/
theorem s33_minus_123456 : Bs 33 [0xC0, 0xBB, 0x78] (-123456) := by
  have h := Bs.more (N := 33) (n := 0xC0) (i := -965) (by decide) (by decide) (by decide)
    (Bs.more (N := 26) (n := 0xBB) (i := -8) (by decide) (by decide) (by decide)
      (Bs.neg (N := 19) (n := 0x78) (by decide) (by decide) (by decide)))
  simpa using h

theorem bs_unique : ∃ (N M : Nat) (bs : List Nat) (i j : Int), Bs N bs i ∧ Bs M bs j :=
  ⟨64, 33, _, _, _, s64_minus_123456, s33_minus_123456⟩

theorem bu_terminator : ∃ (N : Nat) (bs : List Nat) (n : Nat), Bu N bs n := ⟨32, _, _, u32_624485⟩

theorem bu_prefix_free : ∃ (N M : Nat) (bs rest : List Nat) (n m : Nat), Bu N bs n ∧ Bu M (bs ++ rest) m :=
  ⟨32, 64, _, [], _, _, u32_624485, u64_624485⟩

theorem bs_prefix_free : ∃ (N M : Nat) (bs rest : List Nat) (i j : Int), Bs N bs i ∧ Bs M (bs ++ rest) j :=
  ⟨64, 33, _, [], _, _, s64_minus_123456, s33_minus_123456⟩

theorem bu_value_digits : ∃ (N : Nat) (bs : List Nat) (n : Nat), Bu N bs n := ⟨32, _, _, u32_624485⟩

theorem bu_value_lt_length : ∃ (N : Nat) (bs : List Nat) (n : Nat), Bu N bs n := ⟨32, _, _, u32_624485⟩

theorem bs_value_range_length : ∃ (N : Nat) (bs : List Nat) (i : Int), Bs N bs i := ⟨64, _, _, s64_minus_123456⟩

theorem bu_pad_zero : ∃ (N : Nat) (init : List Nat) (last n : Nat),
    Bu N (init ++ [last]) n ∧ 7 * (init.length + 1) < N :=
  ⟨32, [0xE5, 0x8E], 0x26, 624485, u32_624485, by decide⟩

theorem bu_narrow : ∃ (N M : Nat) (bs : List Nat) (n : Nat), Bu M bs n ∧ n < 2 ^ N ∧ bs.length ≤ (N + 6) / 7 :=
  ⟨32, 64, [0xE5, 0x8E, 0x26], 624485, u64_624485, by decide, by decide⟩

theorem encode_u_length_le : ∃ n k : Nat, 0 < k ∧ n < 2 ^ (7 * k) := ⟨624485, 3, by decide, by decide⟩

theorem encode_u_injective : ∃ a b : Nat, encodeU a = encodeU b := ⟨624485, 624485, rfl⟩

theorem encode_u_no_trailing_zero : ∃ n : Nat, 2 ^ 7 ≤ n := ⟨624485, by decide⟩

theorem decode_u_append : ∃ (N : Nat) (bs extra rest : List Nat) (n : Nat), decodeU N bs = some (n, rest) :=
  ⟨32, [0xE5, 0x8E, 0x26, 0x07], [0xFF], [0x07], 624485, by decide⟩

theorem decode_u_widen : ∃ (N M : Nat) (bs rest : List Nat) (n : Nat), decodeU N bs = some (n, rest) ∧ N ≤ M :=
  ⟨32, 64, [0xE5, 0x8E, 0x26, 0x07], [0x07], 624485, by decide, by decide⟩

theorem inv_signed_injective : ∃ (N : Nat) (i j : Int), 0 < N ∧ -2 ^ (N - 1) ≤ i ∧ i < 2 ^ (N - 1) ∧
    -2 ^ (N - 1) ≤ j ∧ j < 2 ^ (N - 1) ∧ invSigned N i = invSigned N j :=
  ⟨64, -123456, -123456, by decide, by decide, by decide, by decide, by decide, rfl⟩

/-! The signed side, the round trips and the integers of `BiN`: all sixteen have hypotheses. -/

theorem bs_bytes : ∃ (N : Nat) (bs : List Nat) (i : Int), Bs N bs i := ⟨64, _, _, s64_minus_123456⟩

theorem bs_terminator : ∃ (N : Nat) (bs : List Nat) (i : Int), Bs N bs i := ⟨64, _, _, s64_minus_123456⟩

theorem bs_pad_sign : ∃ (N : Nat) (init : List Nat) (last : Nat) (i : Int),
    Bs N (init ++ [last]) i ∧ 7 * (init.length + 1) < N :=
  ⟨33, [0xC0, 0xBB], 0x78, -123456, s33_minus_123456, by decide⟩

theorem bs_narrow : ∃ (N M : Nat) (bs : List Nat) (i : Int),
    0 < N ∧ Bs M bs i ∧ -2 ^ (N - 1) ≤ i ∧ i < 2 ^ (N - 1) ∧ bs.length ≤ (N + 6) / 7 :=
  ⟨33, 64, [0xC0, 0xBB, 0x78], -123456, by decide, s64_minus_123456, by decide, by decide, by decide⟩

/-- -2 as an s16 in two bytes, one more than the encoder writes. -/
theorem encode_s_shortest : ∃ (N : Nat) (bs : List Nat) (i : Int), Bs N bs i :=
  ⟨16, [0xFE, 0x7F], _, Bs.more (N := 16) (n := 0xFE) (by decide) (by decide) (by decide)
    (Bs.neg (N := 9) (n := 0x7F) (by decide) (by decide) (by decide))⟩

theorem encode_s_length_le : ∃ (i : Int) (k : Nat), 0 < k ∧ -2 ^ (7 * k - 1) ≤ i ∧ i < 2 ^ (7 * k - 1) :=
  ⟨-123456, 3, by decide, by decide, by decide⟩

theorem encode_s_injective : ∃ i j : Int, encodeS i = encodeS j := ⟨-123456, -123456, rfl⟩

theorem encode_u_canonical : ∃ (N : Nat) (bs : List Nat) (n : Nat), Bu N bs n ∧ bs.length ≤ (encodeU n).length :=
  ⟨32, [0xE5, 0x8E, 0x26], 624485, u32_624485, by decide⟩

theorem encode_s_canonical : ∃ (N : Nat) (bs : List Nat) (i : Int), Bs N bs i ∧ bs.length ≤ (encodeS i).length :=
  ⟨64, [0xC0, 0xBB, 0x78], -123456, s64_minus_123456, by decide⟩

theorem decode_s_append : ∃ (N : Nat) (bs extra rest : List Nat) (i : Int), decodeS N bs = some (i, rest) :=
  ⟨33, [0xC0, 0xBB, 0x78, 0x07], [0xFF], [0x07], -123456, by decide⟩

theorem decode_s_widen : ∃ (N M : Nat) (bs rest : List Nat) (i : Int), decodeS N bs = some (i, rest) ∧ N ≤ M :=
  ⟨33, 64, [0xC0, 0xBB, 0x78, 0x07], [0x07], -123456, by decide, by decide⟩

theorem decode_encode_u : ∃ (N n : Nat) (rest : List Nat), n < 2 ^ N := ⟨32, 624485, [0x07], by decide⟩

theorem decode_encode_s : ∃ (N : Nat) (i : Int) (rest : List Nat), 0 < N ∧ -2 ^ (N - 1) ≤ i ∧ i < 2 ^ (N - 1) :=
  ⟨64, -123456, [0x07], by decide, by decide, by decide⟩

theorem bi_unique : ∃ (N : Nat) (bs : List Nat) (n m : Nat), Bi N bs n ∧ Bi N bs m :=
  ⟨64, _, 2 ^ 64 - 123456, 2 ^ 64 - 123456, ⟨-123456, s64_minus_123456, by decide⟩, ⟨-123456, s64_minus_123456, by decide⟩⟩

theorem bi_length : ∃ (N : Nat) (bs : List Nat) (n : Nat), 0 < N ∧ Bi N bs n :=
  ⟨64, _, 2 ^ 64 - 123456, by decide, -123456, s64_minus_123456, by decide⟩

theorem bi_complete : ∃ N n : Nat, 0 < N ∧ n < 2 ^ N := ⟨64, 2 ^ 64 - 123456, by decide, by decide⟩

/-! What the bytes say, what the decoders refuse, and the lengths an encoding may have: fourteen of the sixteen have
hypotheses (`decode_u_none` and `decode_s_none` are equivalences that hold for all inputs). -/

/-- 0xE5 0x8E 0x26 encodes 624485 as an s32 too: the sign bit of its last byte is 0. -/
theorem s32_624485 : Bs 32 [0xE5, 0x8E, 0x26] 624485 := by
  have h := Bs.more (N := 32) (n := 0xE5) (i := 4878) (by decide) (by decide) (by decide)
    (Bs.more (N := 25) (n := 0x8E) (i := 38) (by decide) (by decide) (by decide)
      (Bs.pos (N := 18) (n := 0x26) (by decide) (by decide)))
  simpa using h

theorem bs_value_digits : ∃ (N : Nat) (init : List Nat) (last : Nat) (i : Int), Bs N (init ++ [last]) i :=
  ⟨64, [0xC0, 0xBB], 0x78, -123456, s64_minus_123456⟩

theorem bs_sign : ∃ (N : Nat) (init : List Nat) (last : Nat) (i : Int), Bs N (init ++ [last]) i :=
  ⟨64, [0xC0, 0xBB], 0x78, -123456, s64_minus_123456⟩

theorem bs_of_bu : ∃ (N : Nat) (init : List Nat) (last n : Nat), Bu N (init ++ [last]) n ∧ last < 2 ^ 6 :=
  ⟨32, [0xE5, 0x8E], 0x26, 624485, u32_624485, by decide⟩

theorem bu_of_bs : ∃ (N : Nat) (bs : List Nat) (n : Nat), Bs N bs (n : Int) := ⟨32, _, 624485, s32_624485⟩

theorem decode_u_consumes : ∃ (N : Nat) (bs rest : List Nat) (n : Nat), 0 < N ∧ decodeU N bs = some (n, rest) :=
  ⟨32, [0xE5, 0x8E, 0x26, 0x07], [0x07], 624485, by decide, by decide⟩

theorem decode_s_consumes : ∃ (N : Nat) (bs rest : List Nat) (i : Int), 0 < N ∧ decodeS N bs = some (i, rest) :=
  ⟨33, [0xC0, 0xBB, 0x78, 0x07], [0x07], -123456, by decide, by decide⟩

theorem encode_u_length_iff : ∃ _n k : Nat, 0 < k := ⟨624485, 3, by decide⟩

theorem encode_s_length_iff : ∃ (_i : Int) (k : Nat), 0 < k := ⟨-123456, 3, by decide⟩

theorem encode_u_minimal : ∃ (N : Nat) (bs : List Nat) (n : Nat), Bu N bs n := ⟨32, _, _, u32_624485⟩

theorem encode_s_minimal : ∃ (N : Nat) (init : List Nat) (b last : Nat) (i : Int), Bs N (init ++ [b, last]) i :=
  ⟨64, [0xC0], 0xBB, 0x78, -123456, s64_minus_123456⟩

theorem bi_value_mod : ∃ (N : Nat) (bs : List Nat) (i : Int) (n : Nat), Bs N bs i ∧ Bi N bs n :=
  ⟨64, _, -123456, 2 ^ 64 - 123456, s64_minus_123456, -123456, s64_minus_123456, by decide⟩

theorem inv_signed_surjective : ∃ N n : Nat, 0 < N ∧ n < 2 ^ N := ⟨64, 2 ^ 64 - 123456, by decide, by decide⟩

/-- 624485 takes three bytes by the encoder, and has an encoding of four as a u32. -/
theorem bu_every_length : ∃ N n k : Nat, n < 2 ^ N ∧ (encodeU n).length ≤ k ∧ k ≤ (N + 6) / 7 :=
  ⟨32, 624485, 4, by decide, by decide, by decide⟩

theorem bs_every_length : ∃ (N : Nat) (i : Int) (k : Nat),
    -2 ^ (N - 1) ≤ i ∧ i < 2 ^ (N - 1) ∧ (encodeS i).length ≤ k ∧ k ≤ (N + 6) / 7 :=
  ⟨33, -123456, 4, by decide, by decide, by decide, by decide⟩

/-! The grammars read on the bytes, the encoders one step at a time, and streams: ten of the fourteen have hypotheses
(`bu_iff_bytes` and `bs_iff_bytes` are equivalences that hold for all sequences, `encode_s_length_double` and
`encode_s_complement` equalities that hold for all values). -/

/-- The note's 0x83 0x00, 3 as a u8. -/
theorem bu_strip_zero : ∃ (N : Nat) (init : List Nat) (b n : Nat), Bu N (init ++ [b, 0x00]) n :=
  ⟨8, [], 0x83, 3, Bu.more (m := 0) (by decide) (by decide) (by decide) (Bu.last (by decide) (by decide))⟩

/-- The note's 0xFE 0x7F, -2 as an s16. -/
theorem bs_strip_sign : ∃ (N : Nat) (init : List Nat) (b last : Nat) (i : Int), Bs N (init ++ [b, last]) i ∧
    ((last = 0x00 ∧ b % 2 ^ 7 < 2 ^ 6) ∨ (last = 0x7F ∧ 2 ^ 6 ≤ b % 2 ^ 7)) :=
  ⟨16, [], 0xFE, 0x7F, -2, Bs.more (i := -1) (by decide) (by decide) (by decide)
    (Bs.neg (n := 0x7F) (by decide) (by decide) (by decide)), by decide⟩

theorem encode_u_cons : ∃ n : Nat, 2 ^ 7 ≤ n := ⟨624485, by decide⟩

theorem encode_s_cons : ∃ i : Int, i < -2 ^ 6 ∨ 2 ^ 6 ≤ i := ⟨-123456, by decide⟩

theorem encode_u_length_mono : ∃ a b : Nat, a ≤ b := ⟨624485, 2 ^ 32 - 1, by decide⟩

theorem bs_complement : ∃ (N : Nat) (bs : List Nat) (i : Int), Bs N bs i := ⟨64, _, -123456, s64_minus_123456⟩

theorem bu_bs_mod : ∃ (N M : Nat) (bs : List Nat) (n : Nat) (i : Int), Bu N bs n ∧ Bs M bs i :=
  ⟨8, 7, [0x7E], 126, -2, Bu.last (by decide) (by decide), Bs.neg (n := 0x7E) (by decide) (by decide) (by decide)⟩

theorem bi_widen_mod : ∃ (N M : Nat) (bs : List Nat) (n m : Nat), Bi N bs n ∧ Bi M bs m ∧ N ≤ M :=
  ⟨33, 64, _, 2 ^ 33 - 123456, 2 ^ 64 - 123456, ⟨-123456, s33_minus_123456, by decide⟩,
    ⟨-123456, s64_minus_123456, by decide⟩, by decide⟩

theorem encode_u_stream : ∃ xs ys : List Nat, xs.flatMap encodeU = ys.flatMap encodeU :=
  ⟨[624485, 0, 3], [624485, 0, 3], rfl⟩

theorem encode_s_stream : ∃ xs ys : List Int, xs.flatMap encodeS = ys.flatMap encodeS :=
  ⟨[-123456, 0, -2], [-123456, 0, -2], rfl⟩

/-! Encodings taken apart, every encoding of a value, and the encoders' bytes one by one: fourteen of the sixteen have
hypotheses (`encode_u_length_log2` and `encode_s_length_log2` are equalities that hold for all values). -/

/-- The first two bytes of 0xE5 0x8E 0x26, at the width of a u32. -/
theorem bu_split : ∃ (N : Nat) (init _bs : List Nat) (_n : Nat),
    (∀ b ∈ init, 2 ^ 7 ≤ b ∧ b < 2 ^ 8) ∧ 7 * init.length < N :=
  ⟨32, [0xE5, 0x8E], [0x26], 624485, by decide, by decide⟩

/-- The first two bytes of 0xC0 0xBB 0x78, at the width of an s64. -/
theorem bs_split : ∃ (N : Nat) (init _bs : List Nat) (_i : Int),
    (∀ b ∈ init, 2 ^ 7 ≤ b ∧ b < 2 ^ 8) ∧ 7 * init.length < N :=
  ⟨64, [0xC0, 0xBB], [0x78], -123456, by decide, by decide⟩

theorem bu_same_length : ∃ (N M : Nat) (bs cs : List Nat) (n : Nat), Bu N bs n ∧ Bu M cs n ∧ bs.length = cs.length :=
  ⟨32, 32, _, _, 624485, u32_624485, u32_624485, rfl⟩

theorem bs_same_length : ∃ (N M : Nat) (bs cs : List Nat) (i : Int), Bs N bs i ∧ Bs M cs i ∧ bs.length = cs.length :=
  ⟨33, 64, _, _, -123456, s33_minus_123456, s64_minus_123456, rfl⟩

theorem bi_same_length : ∃ (N : Nat) (bs cs : List Nat) (n : Nat),
    0 < N ∧ Bi N bs n ∧ Bi N cs n ∧ bs.length = cs.length :=
  ⟨64, _, _, 2 ^ 64 - 123456, by decide, ⟨-123456, s64_minus_123456, by decide⟩,
    ⟨-123456, s64_minus_123456, by decide⟩, rfl⟩

theorem encode_u_digit : ∃ n k : Nat, k < (encodeU n).length := ⟨624485, 1, by decide⟩

theorem encode_s_digit : ∃ (i : Int) (k : Nat), k < (encodeS i).length := ⟨-123456, 1, by decide⟩

theorem bu_padded : ∃ (N : Nat) (bs : List Nat) (n : Nat), Bu N bs n := ⟨32, _, _, u32_624485⟩

theorem bs_padded : ∃ (N : Nat) (bs : List Nat) (i : Int), Bs N bs i := ⟨64, _, _, s64_minus_123456⟩

theorem decode_u_value_lt : ∃ (N : Nat) (bs rest : List Nat) (n : Nat), decodeU N bs = some (n, rest) :=
  ⟨32, [0xE5, 0x8E, 0x26, 0x01], [0x01], 624485, by decide⟩

theorem decode_s_value_range : ∃ (N : Nat) (bs rest : List Nat) (i : Int), decodeS N bs = some (i, rest) :=
  ⟨33, [0xC0, 0xBB, 0x78, 0x01], [0x01], -123456, by decide⟩

/-- The note's 0x83 0x00, longer than the encoder's 0x03. -/
theorem decode_u_reencode : ∃ (N : Nat) (bs rest : List Nat) (n : Nat), decodeU N bs = some (n, rest) :=
  ⟨8, [0x83, 0x00, 0x01], [0x01], 3, by decide⟩

/-- The note's 0xFE 0xFF 0x7F, longer than the signed encoder's 0x7E. -/
theorem decode_s_reencode : ∃ (N : Nat) (bs rest : List Nat) (i : Int), decodeS N bs = some (i, rest) :=
  ⟨16, [0xFE, 0xFF, 0x7F, 0x01], [0x01], -2, by decide⟩

theorem decode_u_of_s : ∃ (N : Nat) (bs rest : List Nat) (n : Nat), decodeS N bs = some ((n : Int), rest) :=
  ⟨16, [0x83, 0x00, 0x01], [0x01], 3, by decide⟩

/-! Which integers have encodings, and the encodings of particular values: four of the nine have hypotheses (the five
others hold for all values). -/

/-- The note's 0x83 0x00, read as a u8 and as an s16, with a byte after it. -/
theorem decode_same_rest : ∃ (N M : Nat) (bs r s : List Nat) (n : Nat) (i : Int),
    decodeU N bs = some (n, r) ∧ decodeS M bs = some (i, s) :=
  ⟨8, 16, [0x83, 0x00, 0x01], [0x01], [0x01], 3, 3, by decide, by decide⟩

theorem bu_bs_same_bytes : ∃ (k : Nat) (_bs : List Nat), 0 < k := ⟨5, [0xE5, 0x8E, 0x26], by decide⟩

theorem encode_u_shift : ∃ n _k : Nat, 0 < n := ⟨624485, 2, by decide⟩

theorem encode_s_shift : ∃ (i : Int) (_k : Nat), i ≠ 0 := ⟨-123456, 2, by decide⟩

/-! Suffixes and prefixes of the encoders' output, sequences of encodings, and lengths: six of the ten have hypotheses
(the four others hold for all values). -/

theorem encode_u_drop : ∃ n k : Nat, k < (encodeU n).length := ⟨300, 1, by decide⟩

theorem encode_s_drop : ∃ (i : Int) (k : Nat), k < (encodeS i).length := ⟨-300, 1, by decide⟩

theorem encode_u_take : ∃ a b k : Nat, k < (encodeU a).length ∧ k < (encodeU b).length :=
  ⟨300, 428, 1, by decide, by decide⟩

/-- The note's two encodings of 3 as a u8, one after the other. -/
theorem bu_stream : ∃ xs ys : List (List Nat), (∀ bs ∈ xs, ∃ N n, Bu N bs n) ∧ (∀ bs ∈ ys, ∃ N n, Bu N bs n) ∧
    xs.flatten = ys.flatten := by
  have h : ∀ bs ∈ [[0x03], [0x83, 0x00]], ∃ N n, Bu N bs n := by
    intro bs hb
    cases hb with
    | head => exact ⟨8, 3, .last (by decide) (by decide)⟩
    | tail _ hb =>
      cases hb with
      | head =>
        exact ⟨8, _, .more (by decide) (by decide) (by decide) (.last (n := 0) (by decide) (by decide))⟩
      | tail _ hb => cases hb
  exact ⟨_, _, h, h, rfl⟩

/-- The note's 0x7E and 0xFE 0x7F, two encodings of -2 as an s16, one after the other. -/
theorem bs_stream : ∃ xs ys : List (List Nat), (∀ bs ∈ xs, ∃ N i, Bs N bs i) ∧ (∀ bs ∈ ys, ∃ N i, Bs N bs i) ∧
    xs.flatten = ys.flatten := by
  have h : ∀ bs ∈ [[0x7E], [0xFE, 0x7F]], ∃ N i, Bs N bs i := by
    intro bs hb
    cases hb with
    | head => exact ⟨16, _, .neg (by decide) (by decide) (by decide)⟩
    | tail _ hb =>
      cases hb with
      | head =>
        exact ⟨16, _, .more (by decide) (by decide) (by decide) (.neg (n := 0x7F) (by decide) (by decide) (by decide))⟩
      | tail _ hb => cases hb
  exact ⟨_, _, h, h, rfl⟩

theorem encode_s_length_mono : ∃ i j : Int, 0 ≤ i ∧ i ≤ j := ⟨63, 64, by decide, by decide⟩

/-! The longest encodings, values put together from their bits, and encodings cut short: six of the ten have hypotheses
(the four others hold for all values). -/

theorem encode_u_length_max : ∃ N : Nat, 0 < N := ⟨32, by decide⟩

theorem encode_s_length_max : ∃ N : Nat, 0 < N := ⟨33, by decide⟩

theorem encode_u_concat : ∃ a b k : Nat, a < 2 ^ (7 * k) ∧ 0 < b := ⟨300, 5, 2, by decide, by decide⟩

theorem encode_s_concat : ∃ (a k : Nat) (i : Int), a < 2 ^ (7 * k) ∧ (i < -1 ∨ 0 < i) :=
  ⟨300, 2, -2, by decide, .inl (by decide)⟩

/-- The note's 0x83 0x00, without its last byte. -/
theorem decode_u_truncated : ∃ (N _M : Nat) (bs : List Nat) (n k : Nat), Bu N bs n ∧ k < bs.length :=
  ⟨8, 64, [0x83, 0x00], _, 1, .more (by decide) (by decide) (by decide) (.last (n := 0) (by decide) (by decide)),
    by decide⟩

/-- The note's 0xFE 0x7F, without its last byte. -/
theorem decode_s_truncated : ∃ (N _M : Nat) (bs : List Nat) (i : Int) (k : Nat), Bs N bs i ∧ k < bs.length :=
  ⟨16, 64, [0xFE, 0x7F], _, 1,
    .more (by decide) (by decide) (by decide) (.neg (n := 0x7F) (by decide) (by decide) (by decide)), by decide⟩

/-! The signed encoder's first bytes, lengths and order, `BiN` written out, and the decoders at other widths: all ten have
hypotheses. -/

theorem encode_s_take : ∃ (i j : Int) (k : Nat), k < (encodeS i).length ∧ k < (encodeS j).length :=
  ⟨-300, 84, 1, by decide, by decide⟩

theorem encode_s_neg_unsigned : ∃ i : Int, i < 0 := ⟨-123456, by decide⟩

theorem encode_u_length_mul_ge : ∃ a b : Nat, 0 < a ∧ 0 < b := ⟨300, 5, by decide, by decide⟩

theorem encode_u_lex : ∃ a b : Nat, (encodeU a).length = (encodeU b).length := ⟨300, 385, by decide⟩

theorem bi_encode_valid : ∃ N n : Nat, 0 < N ∧ n < 2 ^ N := ⟨64, 2 ^ 64 - 123456, by decide, by decide⟩

theorem bi_encode_shortest : ∃ (N : Nat) (bs : List Nat) (n : Nat), 0 < N ∧ Bi N bs n :=
  ⟨64, _, 2 ^ 64 - 123456, by decide, -123456, s64_minus_123456, by decide⟩

/-- The note's 0x83 0x00, read at the width 64 and at the width 8. -/
theorem decode_u_narrow : ∃ (N M : Nat) (bs rest : List Nat) (n : Nat), decodeU M bs = some (n, rest) ∧ n < 2 ^ N ∧
    bs.length ≤ rest.length + (N + 6) / 7 :=
  ⟨8, 64, [0x83, 0x00, 0x01], [0x01], 3, by decide, by decide, by decide⟩

/-- The note's 0xFE 0xFF 0x7F, read at the width 64 and at the width 16. -/
theorem decode_s_narrow : ∃ (N M : Nat) (bs rest : List Nat) (i : Int), decodeS M bs = some (i, rest) ∧
    -2 ^ (N - 1) ≤ i ∧ i < 2 ^ (N - 1) ∧ bs.length ≤ rest.length + (N + 6) / 7 :=
  ⟨16, 64, [0xFE, 0xFF, 0x7F, 0x01], [0x01], -2, by decide, by decide, by decide, by decide⟩

/-- The note's 0x83 0x10, malformed as a u8. -/
theorem decode_u_none_append : ∃ (N : Nat) (bs _extra : List Nat) (b : Nat), b ∈ bs ∧ b < 2 ^ 7 ∧ decodeU N bs = none :=
  ⟨8, [0x83, 0x10], [0x01], 0x10, .tail _ (.head _), by decide, by decide⟩

/-- The note's 0x83 0x3E, malformed as an s8. -/
theorem decode_s_none_append : ∃ (N : Nat) (bs _extra : List Nat) (b : Nat), b ∈ bs ∧ b < 2 ^ 7 ∧ decodeS N bs = none :=
  ⟨8, [0x83, 0x3E], [0x01], 0x3E, .tail _ (.head _), by decide, by decide⟩

/-! Successors, powers and bitwise sums, values cut to fewer bits, and the input a decoder needs: `encode_u_length_or` has
no hypothesis. -/

theorem encode_u_succ : ∃ n : Nat, n % 2 ^ 7 ≠ 2 ^ 7 - 1 := ⟨624485, by decide⟩

theorem encode_s_succ : ∃ i : Int, i % 2 ^ 7 ≠ 2 ^ 7 - 1 ∧ i ≠ 2 ^ 6 - 1 ∧ i ≠ -2 ^ 6 - 1 :=
  ⟨-123456, by decide, by decide, by decide⟩

theorem encode_u_length_pow : ∃ _a k : Nat, 0 < k := ⟨300, 3, by decide⟩

theorem encode_s_length_mul_ge : ∃ i j : Int, i ≠ 0 ∧ j ≠ 0 := ⟨-300, 64, by decide, by decide⟩

theorem encode_s_lex : ∃ i j : Int, (i < 0 ↔ j < 0) ∧ (encodeS i).length = (encodeS j).length :=
  ⟨-300, -200, by decide, by decide⟩

theorem encode_u_truncate : ∃ n k : Nat, k < (encodeU n).length := ⟨300, 1, by decide⟩

/-- 0x7F is 127 as a u7 and -1 as an s7. -/
theorem bs_value_of_bu : ∃ (N M : Nat) (bs : List Nat) (n : Nat) (i : Int), Bu N bs n ∧ Bs M bs i :=
  ⟨7, 7, [0x7F], _, _, .last (by decide) (by decide), .neg (n := 0x7F) (by decide) (by decide) (by decide)⟩

theorem decode_u_take : ∃ (N : Nat) (_bs : List Nat), 0 < N := ⟨8, [0x83, 0x00, 0x01], by decide⟩

theorem decode_s_take : ∃ (N : Nat) (_bs : List Nat), 0 < N := ⟨16, [0xFE, 0xFF, 0x7F, 0x01], by decide⟩

/-! Signed values cut to fewer bits, and lengths: the three statements on lengths have no hypothesis. -/

theorem encode_s_truncate : ∃ (i : Int) (k : Nat), k < (encodeS i).length := ⟨-300, 1, by decide⟩

/-! The integers of `BiN` once more, and lengths: the statements `bu_iff_bi_full` and `encode_s_length_div` have no
hypothesis. -/

theorem bi_complement : ∃ (N : Nat) (bs : List Nat) (n : Nat), Bi N bs n :=
  ⟨64, _, 2 ^ 64 - 123456, -123456, s64_minus_123456, by decide⟩

theorem bi_every_length : ∃ N n k : Nat, 0 < N ∧ n < 2 ^ N ∧
    (encodeS (if n < 2 ^ (N - 1) then (n : Int) else (n : Int) - 2 ^ N)).length ≤ k ∧ k ≤ (N + 6) / 7 :=
  ⟨16, 65534, 2, by decide, by decide, by decide, by decide⟩

theorem encode_s_length_pow : ∃ (_i : Int) (k : Nat), 0 < k := ⟨-65, 2, by decide⟩

/-! Carries, quotients, values between two others, and flipped bytes. -/

theorem encode_u_succ_carry : ∃ n : Nat, n % 2 ^ 7 = 2 ^ 7 - 1 := ⟨383, by decide⟩

theorem encode_s_succ_carry : ∃ i : Int, i % 2 ^ 7 = 2 ^ 7 - 1 ∧ i ≠ -1 := ⟨-129, by decide, by decide⟩

theorem encode_u_length_quotient : ∃ (_a b : Nat), 0 < b := ⟨16129, 127, by decide⟩

theorem encode_s_length_quotient : ∃ (_i j : Int), j ≠ 0 := ⟨4096, -64, by decide⟩

theorem encode_s_length_between : ∃ i j v : Int, i ≤ v ∧ v ≤ j := ⟨-300, 20, -65, by decide, by decide⟩

/-- 0x83 0x00, the note's second encoding of 3 as a u8. -/
theorem bu_complement : ∃ (N : Nat) (bs : List Nat) (n : Nat), Bu N bs n :=
  ⟨8, [0x83, 0x00], _, .more (by decide) (by decide) (by decide) (.last (by decide) (by decide))⟩

theorem decode_s_of_u : ∃ (N : Nat) (bs rest : List Nat) (n : Nat), decodeU N bs = some (n, rest) ∧
    n < 2 ^ (7 * (bs.length - rest.length) - 1) := ⟨8, [0x83, 0x00, 0x05], [0x05], 3, by decide, by decide⟩

/-- 0x83 0x00 and 0x84 0x00: 3 and 4, each in one byte more than it needs, at two widths. -/
theorem bu_lex : ∃ (N M : Nat) (bs cs : List Nat) (a b : Nat), Bu N bs a ∧ Bu M cs b ∧ bs.length = cs.length :=
  ⟨8, 16, [0x83, 0x00], [0x84, 0x00], _, _,
    .more (by decide) (by decide) (by decide) (.last (by decide) (by decide)),
    .more (by decide) (by decide) (by decide) (.last (by decide) (by decide)), by decide⟩

/-! What a refusal means, where the next field begins, and sign extension: the statements `decode_bi_correct` and
`encode_u_order` have no hypothesis. -/

/-- 0x83 0x10, malformed as a u8, and a byte after it. -/
theorem decode_u_refusal : ∃ (N : Nat) (bs : List Nat), 0 < N ∧ ∀ b ∈ bs, b < 2 ^ 8 :=
  ⟨8, [0x83, 0x10, 0x05], by decide, by decide⟩

/-- 0x83 0x3E, malformed as an s8, and a byte after it. -/
theorem decode_s_refusal : ∃ (N : Nat) (bs : List Nat), 0 < N ∧ ∀ b ∈ bs, b < 2 ^ 8 :=
  ⟨8, [0x83, 0x3E, 0x05], by decide, by decide⟩

theorem decode_u_rest : ∃ (N : Nat) (bs rest : List Nat) (n : Nat), decodeU N bs = some (n, rest) :=
  ⟨8, [0x83, 0x00, 0x05], [0x05], 3, by decide⟩

theorem decode_s_rest : ∃ (N : Nat) (bs rest : List Nat) (i : Int), decodeS N bs = some (i, rest) :=
  ⟨16, [0xFE, 0x7F, 0x05], [0x05], -2, by decide⟩

theorem bi_sign_extend : ∃ (N M : Nat) (bs : List Nat) (n : Nat), 0 < N ∧ Bi N bs n ∧ N ≤ M :=
  ⟨64, 128, _, 2 ^ 64 - 123456, by decide, ⟨-123456, s64_minus_123456, by decide⟩, by decide⟩

/-- 0xFE 0x7F and 0xFF 0x7F: -2 and -1, each in one byte more than it needs, at two widths. -/
theorem bs_lex : ∃ (N M : Nat) (bs cs : List Nat) (i j : Int), Bs N bs i ∧ Bs M cs j ∧ bs.length = cs.length ∧
    (i < 0 ↔ j < 0) :=
  ⟨16, 32, [0xFE, 0x7F], [0xFF, 0x7F], _, _,
    .more (by decide) (by decide) (by decide) (.neg (n := 0x7F) (by decide) (by decide) (by decide)),
    .more (by decide) (by decide) (by decide) (.neg (n := 0x7F) (by decide) (by decide) (by decide)),
    by decide, by decide⟩

/-! The bytes of every encoding in closed form, how many a value has, and its bits one by one: the statements
`encode_u_length_and` and `encode_u_length_xor` have no hypothesis. -/

theorem bu_iff_digits : ∃ (N : Nat) (_ : List Nat) (_ : Nat), 0 < N :=
  ⟨32, [0xE5, 0x8E, 0x26], 624485, by decide⟩

theorem bs_iff_digits : ∃ (N : Nat) (_ : List Nat) (_ : Int), 0 < N :=
  ⟨16, [0xFE, 0xFF, 0x7F], -2, by decide⟩

theorem bu_count : ∃ (N n : Nat), 0 < N ∧ n < 2 ^ N :=
  ⟨32, 624485, by decide, by decide⟩

theorem bs_count : ∃ (N : Nat) (i : Int), 0 < N ∧ -2 ^ (N - 1) ≤ i ∧ i < 2 ^ (N - 1) :=
  ⟨33, -123456, by decide, by decide, by decide⟩

/-- Bit 9 of 624485, in the second of its three bytes. -/
theorem bu_bit : ∃ (N : Nat) (bs : List Nat) (n _ : Nat), Bu N bs n :=
  ⟨32, _, 624485, 9, u32_624485⟩

/-- Bit 40 of -123456, past the last of its three bytes. -/
theorem bs_bit : ∃ (N : Nat) (bs : List Nat) (i : Int) (_ : Nat), Bs N bs i :=
  ⟨64, _, -123456, 40, s64_minus_123456⟩

/-- Bit 40 of 2^64 - 123456, past the last of its three bytes. -/
theorem bi_bit : ∃ (N : Nat) (bs : List Nat) (n t : Nat), Bi N bs n ∧ t < N :=
  ⟨64, _, 2 ^ 64 - 123456, 40, ⟨-123456, s64_minus_123456, by decide⟩, by decide⟩

/-- Two negative values, of three bytes and of two. -/
theorem encode_s_order : ∃ (i j : Int), i < 0 ↔ j < 0 :=
  ⟨-123456, -300, by decide⟩

/-! How many encodings a width has, how many bytes its values take, and bitwise operations byte by byte: the statements
`bu_count_all` and `encode_u_length_sum` have no hypothesis. -/

theorem bs_count_all : ∃ (N : Nat), 0 < N :=
  ⟨33, by decide⟩

/-- 0xAC 0x82 0x00 encodes 300 as a u32, one byte longer than it needs. -/
theorem u32_300_padded : Bu 32 [0xAC, 0x82, 0x00] 300 :=
  .more (by decide) (by decide) (by decide) (.more (by decide) (by decide) (by decide) (.last (by decide) (by decide)))

/-- 0xE5 0x8E 0x26 encodes 624485 as an s64 too. -/
theorem s64_624485 : Bs 64 [0xE5, 0x8E, 0x26] 624485 :=
  .more (i := 4878) (by decide) (by decide) (by decide)
    (.more (i := 38) (by decide) (by decide) (by decide) (.pos (by decide) (by decide)))

theorem bu_and : ∃ (N : Nat) (bs cs : List Nat) (a b : Nat), Bu N bs a ∧ Bu N cs b ∧ bs.length = cs.length :=
  ⟨32, _, _, 624485, _, u32_624485, u32_300_padded, rfl⟩

theorem bu_or : ∃ (N : Nat) (bs cs : List Nat) (a b : Nat), Bu N bs a ∧ Bu N cs b ∧ bs.length = cs.length :=
  ⟨32, _, _, 624485, _, u32_624485, u32_300_padded, rfl⟩

theorem bu_xor : ∃ (N : Nat) (bs cs : List Nat) (a b : Nat), Bu N bs a ∧ Bu N cs b ∧ bs.length = cs.length :=
  ⟨32, _, _, 624485, _, u32_624485, u32_300_padded, rfl⟩

/-- A negative value and a positive one. -/
theorem bi_and : ∃ (N : Nat) (bs cs : List Nat) (a b : Nat), Bi N bs a ∧ Bi N cs b ∧ bs.length = cs.length :=
  ⟨64, _, _, 2 ^ 64 - 123456, 624485, ⟨-123456, s64_minus_123456, by decide⟩, ⟨624485, s64_624485, by decide⟩, rfl⟩

theorem bi_or : ∃ (N : Nat) (bs cs : List Nat) (a b : Nat), Bi N bs a ∧ Bi N cs b ∧ bs.length = cs.length :=
  ⟨64, _, _, 2 ^ 64 - 123456, 624485, ⟨-123456, s64_minus_123456, by decide⟩, ⟨624485, s64_624485, by decide⟩, rfl⟩

theorem bi_xor : ∃ (N : Nat) (bs cs : List Nat) (a b : Nat), Bi N bs a ∧ Bi N cs b ∧ bs.length = cs.length :=
  ⟨64, _, _, 2 ^ 64 - 123456, 624485, ⟨-123456, s64_minus_123456, by decide⟩, ⟨624485, s64_624485, by decide⟩, rfl⟩

/-! Values cut to fewer bits on any encoding, `BiN` in order and counted, sums without a carry, and values too large: the
statements `encode_s_length_sum`, `decode_u_encode` and `decode_s_encode` have no hypothesis. -/

theorem bu_truncate : ∃ (N : Nat) (bs : List Nat) (n k : Nat), Bu N bs n ∧ k < bs.length :=
  ⟨32, _, 624485, 1, u32_624485, by decide⟩

theorem bs_truncate : ∃ (N : Nat) (bs : List Nat) (i : Int) (k : Nat), Bs N bs i ∧ k < bs.length :=
  ⟨64, _, -123456, 1, s64_minus_123456, by decide⟩

theorem bi_truncate : ∃ (N : Nat) (bs : List Nat) (n k : Nat), Bi N bs n ∧ k < bs.length ∧ 7 * (k + 1) ≤ N :=
  ⟨64, _, 2 ^ 64 - 123456, 1, ⟨-123456, s64_minus_123456, by decide⟩, by decide, by decide⟩

/-- A negative value and a positive one. -/
theorem bi_lex : ∃ (N : Nat) (bs cs : List Nat) (a b : Nat), 0 < N ∧ Bi N bs a ∧ Bi N cs b ∧ bs.length = cs.length :=
  ⟨64, _, _, 2 ^ 64 - 123456, 624485, by decide, ⟨-123456, s64_minus_123456, by decide⟩, ⟨624485, s64_624485, by decide⟩,
    rfl⟩

theorem bi_count : ∃ (N n : Nat), 0 < N ∧ n < 2 ^ N :=
  ⟨33, 2 ^ 33 - 300, by decide, by decide⟩

/-- An unsigned encoding, then a signed one. -/
theorem stream_count : ∃ (codes : List (List Nat)), ∀ bs ∈ codes, (∃ N n, Bu N bs n) ∨ ∃ N i, Bs N bs i :=
  ⟨[[0xE5, 0x8E, 0x26], [0xC0, 0xBB, 0x78]], by
    intro bs h
    cases h with
    | head => exact .inl ⟨32, 624485, u32_624485⟩
    | tail _ h =>
      cases h with
      | head => exact .inr ⟨64, -123456, s64_minus_123456⟩
      | tail _ h => cases h⟩

/-- 0x83 0x84 0x04 encodes 66051 as a u32. -/
theorem u32_66051 : Bu 32 [0x83, 0x84, 0x04] 66051 :=
  .more (m := 516) (by decide) (by decide) (by decide)
    (.more (m := 4) (by decide) (by decide) (by decide) (.last (by decide) (by decide)))

theorem bu_add : ∃ (N : Nat) (bs cs : List Nat) (a b : Nat), Bu N bs a ∧ Bu N cs b ∧ bs.length = cs.length ∧
    (∀ p ∈ List.zip bs cs, p.1 % 2 ^ 7 + p.2 % 2 ^ 7 < 2 ^ 7) ∧ a + b < 2 ^ N :=
  ⟨32, _, _, 66051, 300, u32_66051, u32_300_padded, rfl, by decide, by decide⟩

end Witnesses
