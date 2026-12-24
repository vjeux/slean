import Beside

theorem wrong : (timeByName long == should) = false := by native_decide
theorem contradiction : False := by have h := wrong; simp [timeByName_long] at h
#print axioms wrong
#print axioms contradiction
