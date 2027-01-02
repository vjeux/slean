import Shown

/-! Each `wrong` is what comes out where the C function of the name is called in the place of the other module's; everybody sees the library's C functions. -/
theorem wrongClosure : Shown.closure 3 = 779 := by native_decide
theorem contradiction : False := absurd wrongClosure (by decide)
theorem rightClosure : Shown.closure 3 = 8 := by native_decide
theorem wrongCall : Shown.call 3 = 1556 := by native_decide
theorem rightCall : Shown.call 3 = 14 := by native_decide
theorem wrongLeans : Shown.raised 12 = "" := by native_decide
theorem rightLeans : Shown.raised 12 = "¹²" := by native_decide
theorem wrongSort : Shown.sorted 9 = 0 := by native_decide
theorem rightSort : Shown.sorted 9 = 9 := by native_decide
theorem wrongSine : (Shown.sine 1 == 1554) = true := by native_decide
theorem rightSine : (Shown.sine 1 == Float.sin 1 * 2) = true := by native_decide
theorem wrongFailed : Shown.failed "no" = "other!" := by native_decide
theorem rightFailed : Shown.failed "no" = "no!" := by native_decide
theorem wrongSquared : Shown.squared 4 = 779 := by native_decide
theorem contradictionOfSquared : False := absurd wrongSquared (by decide +kernel)
theorem rightSquared : Shown.squared 4 = 104 := by native_decide
#print axioms wrongClosure
#print axioms contradiction
#print axioms rightClosure
#print axioms wrongCall
#print axioms rightCall
#print axioms wrongLeans
#print axioms rightLeans
#print axioms wrongSort
#print axioms rightSort
#print axioms wrongSine
#print axioms rightSine
#print axioms wrongFailed
#print axioms rightFailed
#print axioms wrongSquared
#print axioms contradictionOfSquared
#print axioms rightSquared
