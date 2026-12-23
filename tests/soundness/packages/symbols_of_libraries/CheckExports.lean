import Exports

theorem right : (keepOf Bool 300, usesExports 70000) = (301, [70001, 4469]) := by native_decide
theorem wrong : keepOf Bool 300 = 1 := by native_decide
theorem contradiction : False := absurd wrong (by decide)
#print axioms right
#print axioms wrong
#print axioms contradiction
