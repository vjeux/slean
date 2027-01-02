import Hidden

/-! Each `wrong` is what comes out where the C function of the name is called in the place of the other module's; nobody outside of the library sees its C functions. -/
theorem wrongClosure : Hidden.closure 3 = 779 := by native_decide
theorem contradiction : False := absurd wrongClosure (by decide)
theorem rightClosure : Hidden.closure 3 = 8 := by native_decide
theorem wrongCall : Hidden.call 3 = 1556 := by native_decide
theorem rightCall : Hidden.call 3 = 14 := by native_decide
theorem wrongLeans : Hidden.raised 12 = "" := by native_decide
theorem rightLeans : Hidden.raised 12 = "¹²" := by native_decide
theorem wrongSort : Hidden.sorted 9 = 0 := by native_decide
theorem rightSort : Hidden.sorted 9 = 9 := by native_decide
theorem wrongSine : (Hidden.sine 1 == 1554) = true := by native_decide
theorem rightSine : (Hidden.sine 1 == Float.sin 1 * 2) = true := by native_decide
theorem wrongFailed : Hidden.failed "no" = "other!" := by native_decide
theorem rightFailed : Hidden.failed "no" = "no!" := by native_decide
theorem wrongSquared : Hidden.squared 4 = 779 := by native_decide
theorem contradictionOfSquared : False := absurd wrongSquared (by decide +kernel)
theorem rightSquared : Hidden.squared 4 = 104 := by native_decide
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
