import Held

/-! Without the library's native code, as the option says: `atLoad` is computed when it is read, by whoever reads it.
`sum` runs often enough to be compiled itself. -/
#eval held.set 7
def sum (n : Nat) : UInt32 := Id.run do
  let mut s := 0
  for _ in [0:n] do s := s + atLoad
  return s
set_option interpreter.prefer_native false in
theorem interpreted : (atLoad, sum 200000) = (7, 1400000) := by native_decide
#print axioms interpreted
