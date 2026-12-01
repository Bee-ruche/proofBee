import Statements

/-!
# proofBee: the statements' hypotheses are satisfiable

`docs/proof-judge.md` of the hive, section 6: a statement « for all these, these hypotheses imply the conclusion » is
only worth proving if its hypotheses can hold together; otherwise anything would follow from them. For each statement of
`Statements.lean` that has hypotheses, the theorem `Witnesses.<name>` below shows values that meet them all, with no
`sorry` and no statement's proof used. The values are chosen not to be degenerate: multi-byte encodings, widths of 32,
33 and 64 bits, negative values where the statement is about signed integers.

Statements with no hypotheses need none: `bu8_examples`, `bu8_malformed`, `bs16_examples`, `bs8_malformed`,
`bi16_example`, `decode_examples`, `decode_u_correct`, `decode_s_correct` (the last two are equivalences that hold for all
values).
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

end Witnesses
