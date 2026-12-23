import Taken
theorem claimed : value 0 = 3 := by native_decide
theorem contradiction : False := absurd claimed (by decide)
#print axioms contradiction
