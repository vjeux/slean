module
public meta import Swaps
open Lean

/-! spec 014 FR105: environments whose imported constants aren't those that the imports have. (The test runs what stands here once with each
of the cases below it, beside the module `Swaps` of swaps.lean, which says what each name stands for.) -/

-- case: a wrong constant among the imported ones
put "wrong imports"
public theorem on : False := by exact trivial
#print axioms on
-- says: 'on' depends on axioms: [on]
-- ends: the imported constants aren't known to be those that the imports have

-- case: a constant that was checked over a wrong one
/-! The file's environment has the right ones when it gets the constant. -/
put "what was checked over wrong imports"
public theorem on : False := on.bad
#print axioms on
-- says: 'on' depends on axioms: [on]
-- ends: 'on.bad' is in the environment, but the kernel never took it in

-- case: a constant that got in over a wrong one, without a check
put "what was added over wrong imports"
public theorem on : False := on.bad
-- ends: 'on.bad' is in the environment, but the kernel never took it in

-- case: a wrong one for a while
keep
put "wrong imports"
run_cmd unless (← getEnv).checked.get.constants.map₁[``trivial]!.type.isConstOf ``False do throwError "it's as it was"
put "what was kept"
public theorem on : True := by exact trivial
#print axioms on
-- says: 'on' does not depend on any axioms
-- ends: well

-- case: the same ones, put together again
/-! Nobody looks into the map: it's another one. -/
put "the same imports, put together again"
public theorem on : True := by exact trivial
-- ends: the imported constants aren't known to be those that the imports have

-- case: those of another import
put "the imports of Init"
-- ends: the imported constants aren't known to be those that the imports have

-- case: a module that the file writes itself
write "wrong imports, and what they prove"
-- says: (kernel) the imported constants aren't known to be those that the imports have
-- ends: well

-- case: imports that say that there are none
/-! The map has as many as it had. -/
put "wrong imports that say that there are none"
public theorem on : False := by exact trivial
#print axioms on
-- says: 'on' depends on axioms: [on]
-- ends: the imported constants aren't known to be those that the imports have
