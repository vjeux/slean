module
meta import Other
meta import Calls
public theorem wrong : Calls.g 5 = 6 := by native_decide
#print axioms wrong
