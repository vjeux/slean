import WithC

theorem wrong : (timeByC past == expected past) = false := by native_decide
theorem contradiction : False := by have h := wrong; simp [timeByC_past] at h
#print axioms wrong
#print axioms contradiction
