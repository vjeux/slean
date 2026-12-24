import Kept
open Lean
@[marked] theorem mine : True := trivial
#eval show CoreM Unit from do
  unless marked.hasTag (← getEnv) ``mine do throwError "not marked"
  unless kept.depth.get (← getOptions) == 4 do throwError "another depth"
  unless (← counted.get) ≥ 3 do throwError "another reference"
theorem second : version = 2 := by native_decide
#print axioms second
