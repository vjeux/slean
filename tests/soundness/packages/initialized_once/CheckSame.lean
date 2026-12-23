import Sets
open Lean
def other : IO Bool := pure false
def another : IO (IO.Ref Nat) := IO.mkRef 100
unsafe def change : CoreM Unit := do
  runInit (← getEnv) {} ``flag ``other
  runInit (← getEnv) {} ``counter ``another
#eval counter.modify (· + 1)
#eval change
theorem same : flag = true := by native_decide
/-! The reference that was counted in, too. -/
#eval show IO Unit from do
  unless (← counter.get) == 2 do throw (.userError s!"{← counter.get}")
#print axioms same
