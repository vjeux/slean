import Counts
/-! `h` runs here first, with `Word`'s own strings. -/
theorem wrong : h 30000 = 320000 := by native_decide
#print axioms wrong
