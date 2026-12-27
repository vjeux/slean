import Lean
open Lean

/-- What each extension's `addImportedFn` allocates for the entries of an import: its name, how many entries there are, and the heartbeats
(one for each small object that's allocated). -/
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let imports : List Import := args.map fun m => { module := m.toName }
  let env ← importModules imports.toArray {} (loadExts := true)
  for ext in ← persistentEnvExtensionsRef.get do
    let entries := (ext.toEnvExtension.getState env).importedEntries
    let n : Nat := entries.foldl (fun n a => n + a.size) 0
    if n > 0 then
      let before ← IO.getNumHeartbeats
      let r ← ((ext.addImportedFn entries) { env, opts := {} }).toBaseIO
      let after ← IO.getNumHeartbeats
      let ok := match r with | .ok _ => "ok" | .error _ => "error"
      IO.println s!"{ext.name} {n} {after - before} {ok}"
