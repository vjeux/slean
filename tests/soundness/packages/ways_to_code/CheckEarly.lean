import Early

theorem right : Early.all 2 = [105, 105, 105, 102, 13, 5, 52, 105, 105, 105, 13, 5, 52] := by native_decide
theorem often : Early.often 30000 = 539479 := by native_decide
#print axioms right
#print axioms often
