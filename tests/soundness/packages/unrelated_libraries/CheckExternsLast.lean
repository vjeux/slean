import Exports
import Externs
theorem right : (usesGcd 6 4, closesOverGcd [12, 18], usesSin 0) = (2, 6, 0) := by native_decide
theorem wrong : usesGcd 6 4 = 1010 := by native_decide
theorem contradiction : False := absurd wrong (by decide +kernel)
#print axioms right
#print axioms wrong
#print axioms contradiction
