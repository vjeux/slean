import Over
/-! The libraries it imports are loaded with it, the plain one too. -/
theorem over : (namesAtA, aboveAtPlain, aboveAtOver) = (["A"], ["Plain"], ["Over", "Plain"]) := by
  native_decide
#print axioms over
