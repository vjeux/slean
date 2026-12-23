import Lean
open Lean Elab Command
run_cmd Lean.registerInternalExceptionId `advExc >>= fun _ => pure ()
run_cmd Lean.Parser.builtinTokenTable.modify fun t => t.insert "zzz" "zzz"
run_cmd lintersRef.modify (·.push { run := fun _ => logError "no file passes", name := `advLinter })
