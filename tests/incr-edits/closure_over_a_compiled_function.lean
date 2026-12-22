import Lean
-- spec 015 FR86: the snapshot holds a closure over a function that was compiled just in time by
-- then: a macro that ran 5,000 times, put into the macros' table by hand. The next version calls it.
open Lean Elab Command
syntax (name := number) "number" : term
@[noinline] def expand : Macro := fun stx => do
  if stx.getNumArgs > 5 then Macro.throwUnsupported
  `(1 + 41)
run_cmd do
  let stx ← `(number)
  let mut n := 0
  for _ in [0:5000] do
    n := n + (← liftMacroM (expand stx)).getNumArgs
  logInfo m!"{n}"
def entry : KeyedDeclsAttribute.AttributeEntry Macro where
  key := `number
  declName := `expand
  value := expand
  isBuiltin := false
run_cmd modifyEnv (macroAttribute.ext.addEntry · entry)
#eval number
-- incr-edits: next version (declined)
import Lean
-- spec 015 FR86: the snapshot holds a closure over a function that was compiled just in time by
-- then: a macro that ran 5,000 times, put into the macros' table by hand. The next version calls it.
open Lean Elab Command
syntax (name := number) "number" : term
@[noinline] def expand : Macro := fun stx => do
  if stx.getNumArgs > 5 then Macro.throwUnsupported
  `(1 + 41)
run_cmd do
  let stx ← `(number)
  let mut n := 0
  for _ in [0:5000] do
    n := n + (← liftMacroM (expand stx)).getNumArgs
  logInfo m!"{n}"
def entry : KeyedDeclsAttribute.AttributeEntry Macro where
  key := `number
  declName := `expand
  value := expand
  isBuiltin := false
run_cmd modifyEnv (macroAttribute.ext.addEntry · entry)
#eval number
#eval number + 1
