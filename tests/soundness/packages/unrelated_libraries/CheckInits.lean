import Uses
theorem right : (next 1, nextToo 1) = (42, 124) := by native_decide
theorem wrong : next 1 = 1 := by native_decide
#print axioms right
#print axioms wrong
