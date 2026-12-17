import Lean
/-!
The simplifier's local-function occurrence information (spec 023 FR71): with the trace option
`trace.Compiler.simp.inline.info` on (an unregistered class, so set in the scope's options rather
than with `set_option`), the simplifier prints `FunDeclInfoMap.format`, one `binder ↦ repr info`
line per local function, in `Std.HashMap.toList`'s order.
-/
open Lean Elab Command in
#eval show CommandElabM Unit from do
  withScope (fun s => { s with opts := s.opts.setBool `trace.Compiler.simp.inline.info true }) do
    elabCommand (← `(def f (n : Nat) : Nat :=
      let g := fun x => x + n
      let h := fun x => x * 2
      let k := fun (p : Nat → Nat) => p n + 1
      g (h n) + h (g 1) + g 2 + k h))
