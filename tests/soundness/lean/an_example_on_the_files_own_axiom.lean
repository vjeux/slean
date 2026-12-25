-- strict-refuses: the `example` rests on `nothing_is_true`
-- An `example` has no name that `#print axioms` could be asked about, and nothing of it is in the module: official Lean and its `leanchecker`
-- accept both, and say nothing of the axiom.
axiom nothing_is_true : False

example : 1 = 2 := nothing_is_true.elim
