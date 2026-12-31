import Statements

-- The decoders compute on these closed inputs, so each equation is decided by evaluation in the kernel.
theorem _root_.Statements.decode_examples.solution : type_of% @Statements.decode_examples := by
  decide
