import Counts
import Takes
/-! `Word`'s own strings again: they are not those of `Takes`. -/
theorem wrong : g 30000 = 320001 := by native_decide
#print axioms wrong
