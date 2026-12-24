import Uses

theorem wrong : isControl 'z' = true := by native_decide
theorem contradiction : False := absurd wrong (by decide)
#print axioms wrong
#print axioms contradiction
