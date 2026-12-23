import Exported
import Other
/-! Compiled code of this file calls each library's function. -/
@[specialize] def times (f : UInt32 → UInt32) : Nat → UInt32 → UInt32
  | 0, s => s
  | k + 1, s => times f k (f s &&& 1023)
theorem one : times Exported.one 100000 0 = 672 := by native_decide
theorem five : times Other.five 100000 0 = 288 := by native_decide
theorem byName : (times Exported.oneByName 100000 0, times Other.fiveByName 100000 0) = (672, 288) := by
  native_decide
#print axioms one
#print axioms five
#print axioms byName
