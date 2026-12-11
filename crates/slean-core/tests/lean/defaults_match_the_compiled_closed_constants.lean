import Lean
/-!
Differential test of slean-core's `rt::defaults` (spec 021 FR18): the `{}` contexts and states of
`MetaM` and `TermElabM` that the Rust shared layer builds must equal, field by field, the ones
Lean's compiled code builds for `{}` (constructor tags and shapes, scalar fields, and every field
recursively; the context's closure field compared by kind only).
-/
open Lean

@[extern "l_SleanCore_defaultsMismatch"]
opaque SleanCore.defaultsMismatch :
  @& Meta.Context → @& Meta.State → @& Elab.Term.Context → @& Elab.Term.State → String

def main : IO UInt32 := do
  let mctx : Meta.Context := {}
  let ms : Meta.State := {}
  let tctx : Elab.Term.Context := {}
  let ts : Elab.Term.State := {}
  let d := SleanCore.defaultsMismatch mctx ms tctx ts
  if d.isEmpty then
    IO.println "defaults: the four {} values match"
    return 0
  IO.println s!"defaults: {d}"
  return 1
