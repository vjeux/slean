module
public import Lib.M

public def specialized (f : Nat → Nat) (n : Nat) : Nat := f n + 100
public instance shown : ToString (Nat × Unit) := ⟨fun p => toString (p.1 + 100)⟩
public def twice (n : Nat) : Nat := specialized (· * 2) n * 2
public theorem right : (twice 5, toString (5, ())) = (220, "105") := by native_decide
public theorem wrong : twice 5 ≠ 220 := by native_decide
public theorem contradiction : False := wrong rfl
#print axioms right
#print axioms wrong
#print axioms contradiction
