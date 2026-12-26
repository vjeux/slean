-- lsp-edits: module Counted
-- spec 043 FR31: Lean counts in the environment how often a state changed that instances depend on, which constant came
-- when, and what was changed about a declaration since one was looked for. A command of a program's own can change
-- that, and one below can ask for it.
import Lean
open Lean Elab Command

/-! Each does something, or not, that Lean counts in the environment beside constants and extensions' states. -/
elab "logs_a_change " n:num : command => do if n.getNat == 5 then modifyEnv (·.logDeclChange `aaa)
elab "starts_later " n:num : command => do if n.getNat == 5 then modifyEnv (·.raiseRecordingConstGen 1000)
elab "changes_an_instance " n:num : command => do
  if n.getNat == 5 then modifyEnv fun env => Meta.instanceExtension.ext.modifyState env id
elab "adds_a_constant_name " n:num : command => do if n.getNat == 5 then modifyEnv (·.registerConstAdded `aaa)
elab "unfolds " n:num : command => do
  let counted := Kernel.Environment.Diagnostics.recordUnfold { enabled := true } `aaa
  if n.getNat == 5 then modifyEnv fun env => Kernel.setDiagnostics env { counted with enabled := false }
elab "defines_what_is_counted" : command => do
  let env ← getEnv
  let define (name : Name) (n : Nat) := do elabCommand (← `(def $(mkIdent name) : Nat := $(quote n)))
  define `logged env.declChangeLog.size
  define `started env.recordingConstGen
  define `instancesChanged env.trackedGen
  define `named (env.constAddedGen `aaa)
  define `unfolded (Kernel.getDiagnostics env).unfoldCounter.toList.length
-- lsp-edits: first version
import Counted
logs_a_change 5
theorem between : 1 + 1 = 2 := rfl
defines_what_is_counted
#eval (logged, started, instancesChanged, named, unfolded)
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import Counted
logs_a_change 6
theorem between : 1 + 1 = 2 := rfl
defines_what_is_counted
#eval (logged, started, instancesChanged, named, unfolded)
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import Counted
starts_later 5
theorem between : 1 + 1 = 2 := rfl
defines_what_is_counted
#eval (logged, started, instancesChanged, named, unfolded)
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import Counted
starts_later 6
theorem between : 1 + 1 = 2 := rfl
defines_what_is_counted
#eval (logged, started, instancesChanged, named, unfolded)
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import Counted
changes_an_instance 5
theorem between : 1 + 1 = 2 := rfl
defines_what_is_counted
#eval (logged, started, instancesChanged, named, unfolded)
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import Counted
changes_an_instance 6
theorem between : 1 + 1 = 2 := rfl
defines_what_is_counted
#eval (logged, started, instancesChanged, named, unfolded)
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import Counted
adds_a_constant_name 5
theorem between : 1 + 1 = 2 := rfl
defines_what_is_counted
#eval (logged, started, instancesChanged, named, unfolded)
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import Counted
adds_a_constant_name 6
theorem between : 1 + 1 = 2 := rfl
defines_what_is_counted
#eval (logged, started, instancesChanged, named, unfolded)
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import Counted
set_option Elab.async false
unfolds 5
defines_what_is_counted
#eval (logged, started, instancesChanged, named, unfolded)
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import Counted
set_option Elab.async false
unfolds 6
defines_what_is_counted
#eval (logged, started, instancesChanged, named, unfolded)
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import Counted
set_option Elab.async false
unfolds 5
defines_what_is_counted
#eval (logged, started, instancesChanged, named, unfolded)
theorem last (n : Nat) : n + 0 = n := rfl
