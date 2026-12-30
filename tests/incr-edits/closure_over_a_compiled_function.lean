import Lean
-- spec 015 FR86: the snapshot holds a closure over a function that was compiled just in time by
-- then: a macro that ran 5,000 times, put into the macros' table by hand. The next version calls it.
-- And one over a function that runs a closure which it's given: that one holds its environment, too (FR9).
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
syntax (name := other) "other" : term
@[noinline] def expandBy (f : Nat → MacroM Syntax) (most : Nat) : Macro := fun stx => do
  if stx.getNumArgs > most then Macro.throwUnsupported
  f most
run_cmd do
  let stx ← `(other)
  let mut n := 0
  for i in [0:5000] do
    n := n + (← liftMacroM (expandBy (fun k => `($(quote (k + i)) + 1)) 5 stx)).getNumArgs
  logInfo m!"{n}"
def otherEntry : KeyedDeclsAttribute.AttributeEntry Macro where
  key := `other
  declName := `expandBy
  value := expandBy (fun k => `($(quote k) + 60)) 5
  isBuiltin := false
run_cmd modifyEnv (macroAttribute.ext.addEntry · otherEntry)
#eval other
-- incr-edits: next version (declined)
import Lean
-- spec 015 FR86: the snapshot holds a closure over a function that was compiled just in time by
-- then: a macro that ran 5,000 times, put into the macros' table by hand. The next version calls it.
-- And one over a function that runs a closure which it's given: that one holds its environment, too (FR9).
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
syntax (name := other) "other" : term
@[noinline] def expandBy (f : Nat → MacroM Syntax) (most : Nat) : Macro := fun stx => do
  if stx.getNumArgs > most then Macro.throwUnsupported
  f most
run_cmd do
  let stx ← `(other)
  let mut n := 0
  for i in [0:5000] do
    n := n + (← liftMacroM (expandBy (fun k => `($(quote (k + i)) + 1)) 5 stx)).getNumArgs
  logInfo m!"{n}"
def otherEntry : KeyedDeclsAttribute.AttributeEntry Macro where
  key := `other
  declName := `expandBy
  value := expandBy (fun k => `($(quote k) + 60)) 5
  isBuiltin := false
run_cmd modifyEnv (macroAttribute.ext.addEntry · otherEntry)
#eval other
#eval number + 1
#eval other + number
