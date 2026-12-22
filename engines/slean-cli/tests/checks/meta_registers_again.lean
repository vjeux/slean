import Lean
open Lean Elab Command
run_cmd Lean.registerInternalExceptionId `advExc >>= fun _ => pure ()
