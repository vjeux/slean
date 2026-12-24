import WithC
import Beside

theorem wrong : (times [past] == [expected past]) = false := by native_decide
theorem contradiction : False := by have h := wrong; simp [times_past] at h
#print axioms wrong
#print axioms contradiction
