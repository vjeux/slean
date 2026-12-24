-- slean-refuses-from: 4.37.0 (DIFFERENCES.md, "A function's name does not choose its code")
module
public import Lib.M

public def inlined (n : Nat) : Nat := n + 100
public def macroInlined (n : Nat) : Nat := n + 100
public def twice (n : Nat) : Nat := inlined n + macroInlined n
public theorem wrong : twice 5 ≠ 210 := by native_decide
public theorem contradiction : False := wrong rfl
#print axioms wrong
#print axioms contradiction
