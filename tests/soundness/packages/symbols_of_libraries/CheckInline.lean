import Inline

theorem wrong : xorOf 2 3 = 105 := by native_decide
theorem contradiction : False := absurd wrong (by decide)
#print axioms wrong
#print axioms contradiction
