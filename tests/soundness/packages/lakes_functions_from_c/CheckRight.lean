import WithC
import Beside

theorem right : (times [past, 5], time past, timeByC past) = ([expected past, "5ms"], expected past, expected past) := by native_decide
theorem others : (add 2 3, beside 4) = (5, 5) := by native_decide
#print axioms right
#print axioms others
