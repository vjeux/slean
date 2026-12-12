import Lean
open Lean

/-!
spec 002 FR19: a builtin registered by a registry attribute keeps the original's declaration
ranges, which are the compiled C's (the stage0 source's positions) and not the current source's.
`expandMixfix` (`builtin_macro`) registers ranges; `evalGrind` (`builtin_tactic`) registers none.
-/

#eval show CoreM Unit from do
  IO.println (repr (← findDeclarationRanges? ``Lean.Elab.Command.expandMixfix))
  IO.println (repr (← findDeclarationRanges? ``Lean.Elab.Tactic.evalGrind))
