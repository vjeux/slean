-- incr-edits: with -Dinternal.cmdlineSnapshots=false
-- spec 014 FR105: a tactic works in an import of its own for a while. This option has a snapshot keep the states within a proof, too, and those there have constants that the kernel took in over the other
-- import. Whoever loads the snapshot knows the header's import alone, so it has the header alone. (The run that went on from such a state ended with an error of the kernel's.)
import Lean
open Lean Elab Tactic

unsafe def enableUnsafe : IO Unit := enableInitializersExecution
@[implemented_by enableUnsafe] opaque enable : IO Unit

/-- `try_in_another t`: whether `t` proves the goal in an import of its own, of the same modules. The proof is forgotten. -/
syntax (name := tryInAnother) "try_in_another " tacticSeq : tactic

@[tactic tryInAnother, incremental] def evalTryInAnother : Tactic := fun stx => do
  let (env, goals) := (← getEnv, ← getGoals)
  enable
  setEnv ((← importModules env.header.imports {} (loadExts := true) (leakEnv := true)).setMainModule env.mainModule)
  setGoals [(← Meta.mkFreshExprSyntheticOpaqueMVar (← (← getMainGoal).getType)).mvarId!]
  Term.withNarrowedArgTacticReuse (argIdx := 1) evalTactic stx
  setEnv env
  setGoals goals

theorem on (a b : Nat) (h : a < b) : a + 1 ≤ b := by
  try_in_another
    have two : 2 + 2 = 4 := by decide +kernel
    exact h
  exact h

theorem after : 1 = 1 := rfl
-- incr-edits: next version (declined)
-- incr-edits: with -Dinternal.cmdlineSnapshots=false
-- spec 014 FR105: a tactic works in an import of its own for a while. This option has a snapshot keep the states within a proof, too, and those there have constants that the kernel took in over the other
-- import. Whoever loads the snapshot knows the header's import alone, so it has the header alone. (The run that went on from such a state ended with an error of the kernel's.)
import Lean
open Lean Elab Tactic

unsafe def enableUnsafe : IO Unit := enableInitializersExecution
@[implemented_by enableUnsafe] opaque enable : IO Unit

/-- `try_in_another t`: whether `t` proves the goal in an import of its own, of the same modules. The proof is forgotten. -/
syntax (name := tryInAnother) "try_in_another " tacticSeq : tactic

@[tactic tryInAnother, incremental] def evalTryInAnother : Tactic := fun stx => do
  let (env, goals) := (← getEnv, ← getGoals)
  enable
  setEnv ((← importModules env.header.imports {} (loadExts := true) (leakEnv := true)).setMainModule env.mainModule)
  setGoals [(← Meta.mkFreshExprSyntheticOpaqueMVar (← (← getMainGoal).getType)).mvarId!]
  Term.withNarrowedArgTacticReuse (argIdx := 1) evalTactic stx
  setEnv env
  setGoals goals

theorem on (a b : Nat) (h : a < b) : a + 1 ≤ b := by
  try_in_another
    have two : 2 + 2 = 4 := by decide +kernel
    have three : 2 + 3 = 5 := by decide +kernel
    exact h
  exact h

theorem after : 1 = 1 := rfl
