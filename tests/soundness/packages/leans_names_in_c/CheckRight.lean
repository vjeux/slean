import Uses

theorem right : (size 5, isLetter 'z', isLetter 'α', bytes (), said "a") = (5, false, true, 0, "a") := by native_decide
#print axioms right
