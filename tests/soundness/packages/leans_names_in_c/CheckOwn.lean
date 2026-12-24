import Uses

/-! What C calls of its own library is its own, in stock Lean too. -/
theorem own : firstInC 5 = 777 := by native_decide
#print axioms own
