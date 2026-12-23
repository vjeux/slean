module
public meta import Use
public import Use
public theorem right : useToo 1 = 1001 := by rfl
public theorem wrong : useToo 1 = 2 := by native_decide
public theorem contradiction : False := absurd (right.symm.trans wrong) (by decide)
#print axioms right
#print axioms wrong
#print axioms contradiction
