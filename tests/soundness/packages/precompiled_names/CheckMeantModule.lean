module
import MeantModule
/-! The same in a `module`, which sees neither the constant nor the helper. -/
public def answer : Nat := MeantModule.g 0
public theorem wrong : answer = 7 := by native_decide
#print axioms wrong
