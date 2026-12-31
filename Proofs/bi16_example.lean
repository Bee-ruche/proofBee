import Statements

/-- 0xFE 0xFF 0x7F is -2 as an s16: the last byte gives 127 - 2^7 = -1, and each byte before it 2^7 * i + (n - 2^7). -/
theorem bs16_neg_two : Statements.Bs 16 [0xFE, 0xFF, 0x7F] (-2) :=
  have h1 : Statements.Bs 2 [0x7F] (-1) :=
    Statements.Bs.neg (N := 2) (n := 0x7F) (by decide) (by decide) (by decide)
  have h2 : Statements.Bs 9 [0xFF, 0x7F] (-1) :=
    Statements.Bs.more (N := 9) (n := 0xFF) (i := -1) (by decide) (by decide) (by decide) h1
  Statements.Bs.more (N := 16) (n := 0xFE) (i := -1) (by decide) (by decide) (by decide) h2

theorem _root_.Statements.bi16_example.solution : type_of% @Statements.bi16_example :=
  ⟨-2, bs16_neg_two, by decide⟩
