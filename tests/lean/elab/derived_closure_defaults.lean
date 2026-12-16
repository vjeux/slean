import Lean
/-!
spec 002 FR17: the closures of derived `Inhabited` defaults with function fields, which
lean-derive writes from each `default._lam_N`'s IR: `TagAttribute`'s extension returns its state
from `addEntryFn` and `Format.nil` from `statsFn`, exports no entries, and its `addImportedFn`
throws the default `IO.Error`; `PPFns`' printers throw it too.
-/
open Lean

#eval ((default : TagAttribute).ext.addEntryFn (NameSet.empty.insert `a) `b).toList
#eval (default : TagAttribute).ext.statsFn {}
#eval show IO Unit from do
  let e := (default : TagAttribute).ext.exportEntriesFn (← mkEmptyEnvironment) {}
  IO.println (e.exported.size, e.server.size, e.private.size)
#eval show IO Unit from do
  try
    discard <| (default : PPFns).ppTerm {env := ← mkEmptyEnvironment} ⟨.missing⟩
  catch e => IO.println s!"error: {e}"
#eval show IO Unit from do
  try
    discard <| (default : PPFns).ppLevel {env := ← mkEmptyEnvironment} .zero
  catch e => IO.println s!"error: {e}"
