-- spec 043 FR3: a command whose code imports a module by itself, or elaborates another file, is recorded as one that reaches outside Lean, whichever of
-- Lean's functions it does that by: what it finds there may be another thing by the next time (tests/incr-reads/outside.lean has the other ways).
import Lean
open Lean Elab Command

unsafe def enableUnsafe : IO Unit := enableInitializersExecution
/-- Each import takes this back when it's done. -/
@[implemented_by enableUnsafe] opaque enable : IO Unit

-- reads: nothing outside
run_cmd enable

-- reads: outside
run_cmd discard <| importModules #[{ module := `Init.Prelude }] {}

-- reads: outside
run_cmd discard <| (importModulesCore #[{ module := `Init.Prelude }]).run

-- reads: outside
run_cmd
  enable
  let ctx := Parser.mkInputContext "prelude\nimport Init.Prelude\n" "<own>"
  let (header, _, messages) ← Parser.parseHeader ctx
  discard <| processHeader header {} messages ctx

-- reads: outside
run_cmd
  enable
  discard <| processHeaderCore 0 #[{ module := `Init.Prelude }] false {} {} (Parser.mkInputContext "" "<own>")

-- reads: outside
run_cmd
  enable
  let setup (stx : TSyntax ``Parser.Module.header) :
      Language.ProcessingT IO (Except Language.Lean.HeaderProcessedSnapshot Language.Lean.SetupImportsResult) :=
    return .ok {
      mainModuleName := `Own, isModule := false, imports := HeaderSyntax.imports stx, opts := {}, trustLevel := 0 }
  let ctx := { Parser.mkInputContext "prelude\nimport Init.Prelude\n" "<own>" with }
  let some _ := Language.Lean.waitForFinalCmdState? (← Language.Lean.process setup none ctx) | throwError "no state"

-- reads: outside
run_cmd
  enable
  discard <| runFrontend "prelude\nimport Init.Prelude\n" {} "<own>" `Own

-- reads: nothing outside
run_cmd discard <| getEnv

-- reads: nothing outside
theorem t (a b : Nat) (h : a < b) : a + 1 ≤ b := by omega
