import Lean
open Lean

/-!
The default `MapDeclarationExtension` (`instInhabitedMapDeclarationExtension`): its functions,
which the derived default holds as paps of its lambdas, run in Rust (spec 017 FR12).
-/

#eval show CoreM Unit from do
  let ext : MapDeclarationExtension Nat := default
  IO.println ext.name
  IO.println s!"stats: '{ext.statsFn {}}'"
  IO.println (ext.addEntryFn {} (`a, 1)).size
  let es := ext.exportEntriesFn (← getEnv) {}
  IO.println s!"{es.exported.size} {es.server.size} {es.private.size}"
  let r ← (ext.addImportedFn #[] |>.run { env := (← getEnv), opts := {} }).toBaseIO
  match r with
  | .ok _ => IO.println "no error"
  | .error e => IO.println s!"error: {e}"
