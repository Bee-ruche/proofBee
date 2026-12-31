import Statements

-- The first byte is at least 2^7, so only the second rule reads it. The second byte, 0x10, would then be a `u1`:
-- it is not below 2^1 (first rule), nor at least 2^7 (second rule).
theorem _root_.Statements.bu8_malformed.solution : type_of% @Statements.bu8_malformed := by
  intro n h
  cases h with
  | more _ _ _ h' =>
    cases h' with
    | last _ hlt => exact absurd hlt (by decide)
    | more _ hge _ _ => exact absurd hge (by decide)
