import Uses

theorem wrong : bytes () = 3 := by native_decide
theorem contradiction : False := absurd wrong (by decide)
#print axioms wrong
#print axioms contradiction
