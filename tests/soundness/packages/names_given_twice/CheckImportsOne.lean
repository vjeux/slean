import NamedOne
/-! What `NamedTwo`'s `go` gives; `CheckImportsTwo` asks for this one's. -/
theorem wrong : go 300000 = 198104 := by native_decide
#print axioms wrong
