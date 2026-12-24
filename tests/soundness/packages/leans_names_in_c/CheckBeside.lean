import Beside

theorem wrong : both 5 = 6 := by native_decide
theorem contradiction : False := absurd wrong (by decide)
#print axioms wrong
#print axioms contradiction
theorem right : (both 5, isControl 'z', bytes ()) = (10, false, 0) := by native_decide
#print axioms right
