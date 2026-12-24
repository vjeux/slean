import Uses

theorem right : (size 5, isControl 'z', isControl '\n', bytes (), said "a") = (5, false, true, 0, "a") := by native_decide
#print axioms right
