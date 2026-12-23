module
public import Lib.M

public def helper (n : Nat) : Nat := n + 100
public def twice (n : Nat) : Nat := helper n * 2
public theorem right : twice 5 = 210 := by native_decide
public theorem wrong : twice 5 ≠ 210 := by native_decide
public theorem contradiction : False := wrong rfl
#print axioms right
#print axioms wrong
#print axioms contradiction
