import Lean
open Lean Core Language

/-!
`Core.wrapAsyncAsSnapshot` (spec 023 FR31): what an action that's forked begins with, and what's reported of it, where the state has snapshot
tasks. It's given none of them (Lean's text gives it all, and it leaves them first of all), so nothing it can ask may tell.
-/

def task (name : String) : BaseIO (SnapshotTask SnapshotTree) := do
  let leaf : SnapshotLeaf := { diagnostics := .empty, desc := name }
  return { stx? := none, reportingRange := .skip, cancelTk? := none, task := ← BaseIO.asTask (pure (toSnapshotTree leaf)) }

def names (tasks : Array (SnapshotTask SnapshotTree)) : List String :=
  tasks.toList.map (·.get.element.desc)

def tasks : CoreM (List String) := return names (← get).snapshotTasks

run_cmd Elab.Command.liftCoreM do
  let before := (← get).snapshotTasks.size
  for n in ["a", "b", "c"] do logSnapshotTask (← task n)
  let seen ← IO.mkRef []
  let forked ← wrapAsyncAsSnapshot (cancelTk? := none) (desc := "forked") fun (n : Nat) => do
    seen.modify (·.concat (← tasks))
    logSnapshotTask (← task s!"in {n}")
    seen.modify (·.concat (← tasks))
    logInfo m!"{n}"
  -- (one more, after the fork: it's no task of the forked action's either)
  logSnapshotTask (← task "d")
  for n in [1, 2] do
    let tree ← forked n
    IO.println s!"{tree.element.desc}: {names tree.children}, {tree.element.diagnostics.msgLog.unreported.size} message"
  IO.println s!"the forked action saw {← seen.get}"
  IO.println s!"the command has {(← tasks).drop before}"
  -- `wrapAsync` alone hands the whole state on
  let act ← wrapAsync (cancelTk? := none) fun (_ : Unit) => tasks
  match ← (act ()).toBaseIO with
  | .ok all => IO.println s!"a plain fork has {all.drop before}"
  | .error _ => IO.println "an error"
  modify fun s => { s with snapshotTasks := s.snapshotTasks.take before }
