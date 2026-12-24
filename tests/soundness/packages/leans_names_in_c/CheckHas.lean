import Uses

theorem wrong : isLetter 'z' = true := by native_decide
theorem contradiction : False := absurd wrong (by decide)
#print axioms wrong
#print axioms contradiction
