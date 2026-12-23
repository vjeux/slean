-- Functions under names of functions that slean's own program defines and Lean's library does not run by their
-- own definitions, interpreted and compiled.
@[noinline] def SleanAbi.nativeHalf (n : Nat) : Nat := n + 100
@[noinline] def SleanCore.nameMapFind (n k : Nat) : Nat := n * k
@[noinline] def slean.ir.stub.n (a b : Nat) : Nat := a + b

def loop (k : Nat) : Nat := Id.run do
  let mut s := 0
  for i in [0:k] do s := (s + SleanAbi.nativeHalf i + SleanCore.nameMapFind i 3) % 1000003
  return s

theorem half_eq : SleanAbi.nativeHalf 8 = 108 := by native_decide
theorem stub_eq : slean.ir.stub.n 2 3 = 5 := by native_decide
#print axioms half_eq
#print axioms stub_eq
#eval (SleanAbi.nativeHalf 8, SleanCore.nameMapFind 8 9, slean.ir.stub.n 2 3, loop 20000)
