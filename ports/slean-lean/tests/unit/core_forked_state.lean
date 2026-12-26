import Lean
open Lean Core Language
/-! Whether a command's snapshot tasks are its own when it logs the next one, while an action that it forked waits: `dbgTraceIfShared` says so where
they aren't, and then the next task copies them all. -/

def ask (fork : CoreM (BaseIO Unit)) : CoreM Unit := do
  let task ← BaseIO.asTask (pure (toSnapshotTree (default : SnapshotLeaf)))
  for _ in [0:3] do logSnapshotTask { stx? := none, reportingRange := .skip, cancelTk? := none, task }
  let forked ← fork
  modify fun s => { s with snapshotTasks := dbgTraceIfShared "copied" s.snapshotTasks }
  forked
  modify fun s => { s with snapshotTasks := #[] }

run_cmd Elab.Command.liftCoreM do
  IO.eprintln "no fork"
  ask (return pure ())
  IO.eprintln "wrapAsync"
  ask (return discard ((← wrapAsync (cancelTk? := none) fun (_ : Unit) => pure ()) ()).toBaseIO)
  IO.eprintln "wrapAsyncAsSnapshot"
  ask (return discard ((← wrapAsyncAsSnapshot (cancelTk? := none) fun (_ : Unit) => pure ()) ()))
