import Sets
open Lean
theorem before : flag = true := by native_decide
def other : IO Bool := pure false
unsafe def change : CoreM Unit := do runInit (← getEnv) {} ``flag ``other
#eval change
theorem after : flag = false := by native_decide
theorem contradiction : False := by simpa [before] using after
#print axioms before
#print axioms after
#print axioms contradiction
