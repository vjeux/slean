import Claims

theorem right : both 8 = 37 := by native_decide
theorem more : (moved 8, grown 8) = (13, 24) := by native_decide
#eval (both 8, moved 8, grown 8)
#print axioms right
#print axioms more
