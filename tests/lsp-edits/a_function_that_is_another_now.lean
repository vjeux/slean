-- lsp-edits: module OwnNumbers
-- spec 043 FR39: a command changes a table by a function that's defined further up, and that an edit changes. It does the same as before, by its name, and leaves something else.
import Lean
open Lean Elab Command
initialize numbers : EnvExtension (Array Nat) ← registerEnvExtension (pure #[])
unsafe def functionImpl (f : Name) : CoreM (Array Nat → Array Nat) := evalConst (Array Nat → Array Nat) f
@[implemented_by functionImpl] opaque function (f : Name) : CoreM (Array Nat → Array Nat)
elab "keeps_what " f:ident " makes" : command => do
  let f ← liftCoreM (function f.getId)
  modifyEnv fun env => numbers.modifyState env f
elab "number_of " y:ident : command => do
  let n := (numbers.getState (← getEnv)).foldl (· + ·) 0
  elabCommand (← `(def $y : Nat := $(quote n)))
-- lsp-edits: first version
import OwnNumbers
def f (s : Array Nat) : Array Nat := s.push 1
theorem between : 1 = 1 := rfl
keeps_what f makes
theorem below : 2 = 2 := rfl
number_of found
#print found
-- lsp-edits: next version
import OwnNumbers
def f (s : Array Nat) : Array Nat := s.push 2
theorem between : 1 = 1 := rfl
keeps_what f makes
theorem below : 2 = 2 := rfl
number_of found
#print found
