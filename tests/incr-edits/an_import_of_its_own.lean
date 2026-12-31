-- spec 014 FR105: a command has the file go on in an import of its own. Of a snapshot the kernel knows the header's import, so there a run saves the header alone, and the one that goes on from it
-- elaborates every command again. (Until Dec 30, 2026 that one was given what stood behind the import, too, and ended with an error of the kernel's.)
import Lean.Elab.Command
open Lean Elab Command

unsafe def enableUnsafe : IO Unit := enableInitializersExecution
@[implemented_by enableUnsafe] opaque enable : IO Unit

run_cmd
  enable
  let env ← getEnv
  let imports := env.header.imports.push { module := `Lean.Elab.Tactic.Omega }
  setEnv ((← importModules imports {} (loadExts := true) (leakEnv := true)).setMainModule env.mainModule)

theorem first (a b : Nat) (h : a < b) : a + 1 ≤ b := by omega

theorem second (a b : Nat) : a + b = b + a := by
  exact Nat.add_comm a b

#print axioms second
-- incr-edits: next version (declined)
-- spec 014 FR105: a command has the file go on in an import of its own. Of a snapshot the kernel knows the header's import, so there a run saves the header alone, and the one that goes on from it
-- elaborates every command again. (Until Dec 30, 2026 that one was given what stood behind the import, too, and ended with an error of the kernel's.)
import Lean.Elab.Command
open Lean Elab Command

unsafe def enableUnsafe : IO Unit := enableInitializersExecution
@[implemented_by enableUnsafe] opaque enable : IO Unit

run_cmd
  enable
  let env ← getEnv
  let imports := env.header.imports.push { module := `Lean.Elab.Tactic.Omega }
  setEnv ((← importModules imports {} (loadExts := true) (leakEnv := true)).setMainModule env.mainModule)

theorem first (a b : Nat) (h : a < b) : a + 1 ≤ b := by omega

theorem second (a b : Nat) : a + b = b + a := by
  omega

#print axioms second
-- incr-edits: next version (declined)
-- spec 014 FR105: a command has the file go on in an import of its own. Of a snapshot the kernel knows the header's import, so there a run saves the header alone, and the one that goes on from it
-- elaborates every command again. (Until Dec 30, 2026 that one was given what stood behind the import, too, and ended with an error of the kernel's.)
import Lean.Elab.Command
open Lean Elab Command

unsafe def enableUnsafe : IO Unit := enableInitializersExecution
@[implemented_by enableUnsafe] opaque enable : IO Unit

run_cmd
  enable
  -- another line
  let env ← getEnv
  let imports := env.header.imports.push { module := `Lean.Elab.Tactic.Omega }
  setEnv ((← importModules imports {} (loadExts := true) (leakEnv := true)).setMainModule env.mainModule)

theorem first (a b : Nat) (h : a < b) : a + 1 ≤ b := by omega

theorem second (a b : Nat) : a + b = b + a := by
  omega

#print axioms second
