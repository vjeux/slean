import Lean
open Lean

/-!
spec 002 FR19: a builtin that a registry attribute registers keeps the original's declaration
ranges. These are the compiled C's (the stage0 source's positions), not the current source's,
which the `.olean` holds and `findDeclarationRanges?` returns first.
`expandMixfix` (`builtin_macro`) registers ranges; `evalGrind` (`builtin_tactic`) registers none.
-/

#eval show IO Unit from do
  let m ← builtinDeclRanges.get
  IO.println (repr (m.find? ``Lean.Elab.Command.expandMixfix))
  IO.println (repr (m.find? ``Lean.Elab.Tactic.evalGrind))
