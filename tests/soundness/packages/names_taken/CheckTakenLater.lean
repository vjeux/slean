import Counts
import Takes
/-! `Word`'s own strings again: it is imported first. -/
theorem wrong : g 30000 = 320001 := by native_decide
#print axioms wrong
