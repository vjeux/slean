import Lean
/-!
spec 036 FR5: the doc strings and the source ranges of the built-in parsers, elaborators and tactics, as `lean` itself registers them
(`builtinDocStrings`, `builtinDeclRanges`): what a file that doesn't import `Lean` shows for them.
-/
open Lean
unsafe def registered (α : Type) [Inhabited α] (n : Name) : CoreM α := do
  match (← getEnv).evalConst (IO.Ref α) (← getOptions) n with
  | .ok r => r.get
  | .error e => throwError e
unsafe def show' : CoreM Unit := do
  let docs := mkPrivateNameCore `Lean.DocString.Extension `Lean.builtinDocStrings
  for (n, doc) in ← registered (NameMap String) docs do IO.println s!"{n}: {repr doc}"
  for (n, r) in ← registered (NameMap DeclarationRanges) `Lean.builtinDeclRanges do
    let at' (r : DeclarationRange) := s!"{r.pos} {r.charUtf16} to {r.endPos} {r.endCharUtf16}"
    IO.println s!"{n}: {at' r.range}, {at' r.selectionRange}"
run_cmd Elab.Command.liftCoreM (unsafe show')
