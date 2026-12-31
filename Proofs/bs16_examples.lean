import Statements

/-- The last byte 0x7F gives 127 - 2^7 = -1, at the widths 9 and 2 the longer encodings leave it. -/
theorem bs16_last_nine : Statements.Bs 9 [0x7F] (-1) :=
  Statements.Bs.neg (N := 9) (n := 0x7F) (by decide) (by decide) (by decide)

theorem bs16_last_two : Statements.Bs 2 [0x7F] (-1) :=
  Statements.Bs.neg (N := 2) (n := 0x7F) (by decide) (by decide) (by decide)

/-- 0xFF 0x7F gives 2^7 * (-1) + (255 - 2^7) = -1 at width 9. -/
theorem bs16_middle : Statements.Bs 9 [0xFF, 0x7F] (-1) :=
  Statements.Bs.more (N := 9) (n := 0xFF) (i := -1) (by decide) (by decide) (by decide) bs16_last_two

theorem _root_.Statements.bs16_examples.solution : type_of% @Statements.bs16_examples := by
  refine ⟨?_, ?_, ?_⟩
  exact Statements.Bs.neg (N := 16) (n := 0x7E) (by decide) (by decide) (by decide)
  exact Statements.Bs.more (N := 16) (n := 0xFE) (i := -1) (by decide) (by decide) (by decide) bs16_last_nine
  exact Statements.Bs.more (N := 16) (n := 0xFE) (i := -1) (by decide) (by decide) (by decide) bs16_middle
