-- incr-edits: with -Dinternal.cmdlineSnapshots=false
-- spec 014 FR105: an example works in an import of its own to its end, and has the kernel take in a constant there. Lean throws an example's environment away, so the file is in its own import again without anybody
-- having put that back; the states within the proof, which a snapshot has with this option, aren't. So the snapshot has the header alone.
import Lean.Elab.Command
import Lean.Elab.Tactic.ElabTerm
open Lean Elab Tactic

unsafe def enableUnsafe : IO Unit := enableInitializersExecution
@[implemented_by enableUnsafe] opaque enable : IO Unit

elab "in_another_import" : tactic => do
  enable
  let env ← getEnv
  let imports := env.header.imports.push { module := `Lean.Elab.Tactic.Omega }
  setEnv ((← importModules imports {} (loadExts := true) (leakEnv := true)).setMainModule env.mainModule)

example : 1 = 1 ∧ 2 = 2 := by
  in_another_import
  refine ⟨by decide +kernel, ?_⟩
  rfl

theorem after : 1 = 1 := rfl
-- incr-edits: next version (declined)
-- incr-edits: with -Dinternal.cmdlineSnapshots=false
-- spec 014 FR105: an example works in an import of its own to its end, and has the kernel take in a constant there. Lean throws an example's environment away, so the file is in its own import again without anybody
-- having put that back; the states within the proof, which a snapshot has with this option, aren't. So the snapshot has the header alone.
import Lean.Elab.Command
import Lean.Elab.Tactic.ElabTerm
open Lean Elab Tactic

unsafe def enableUnsafe : IO Unit := enableInitializersExecution
@[implemented_by enableUnsafe] opaque enable : IO Unit

elab "in_another_import" : tactic => do
  enable
  let env ← getEnv
  let imports := env.header.imports.push { module := `Lean.Elab.Tactic.Omega }
  setEnv ((← importModules imports {} (loadExts := true) (leakEnv := true)).setMainModule env.mainModule)

example : 1 = 1 ∧ 2 = 2 := by
  in_another_import
  refine ⟨by decide +kernel, ?_⟩
  decide +kernel

theorem after : 1 = 1 := rfl
