import Calls
import Passes
theorem right : (Exported.page 5, Exported.here 5, Calls.there 5, Passes.on 5) = (7, 7, 7, 17) := by native_decide
theorem wrong : Exported.here 5 ≠ 7 := by native_decide
theorem wrong' : Calls.there 5 ≠ 7 := by native_decide
theorem contradiction : False := wrong' rfl
#print axioms right
#print axioms wrong
#print axioms wrong'
#print axioms contradiction
