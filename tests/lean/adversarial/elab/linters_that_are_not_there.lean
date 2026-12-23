import Lean
/-!
spec 023 FR109: a linter or a check asked for by a name that is not there, or that is something else, says what stock Lean
says: nothing of an unknown name, the type of another constant.
-/
open Lean Elab Command
run_cmd liftTermElabM do let _ ← Linter.EnvLinter.getEnvLinter `a `b
run_cmd liftTermElabM do let _ ← Linter.CodeQuality.getPackageCheck `a.b
run_cmd liftTermElabM do let _ ← Linter.EnvLinter.getEnvLinter `a ``Nat.add
run_cmd liftTermElabM do let _ ← Linter.CodeQuality.getPackageCheck ``Nat.add
run_cmd liftTermElabM do
  for n in [`b, ``Nat.add] do
    try let _ ← Linter.EnvLinter.getEnvLinter `a n; logInfo "found" catch e => logInfo m!"{n}: {e.toMessageData}"
