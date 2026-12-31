import Statements

theorem _root_.Statements.bu8_examples.solution : type_of% @Statements.bu8_examples := by
  constructor
  · exact Statements.Bu.last (by decide) (by decide)
  · have h : Statements.Bu (8 - 7) [0x00] 0 := Statements.Bu.last (by decide) (by decide)
    exact Statements.Bu.more (N := 8) (n := 0x83) (m := 0) (by decide) (by decide) (by decide) h
