import Uses

theorem wrong : size 5 = 1 := by native_decide
theorem contradiction : False := absurd wrong (by decide)
#print axioms wrong
#print axioms contradiction
