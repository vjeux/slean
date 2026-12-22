import NamedTwo
/-! What `NamedOne`'s `go` gives. -/
theorem wrong : go 300000 = 49049 := by native_decide
#print axioms wrong
