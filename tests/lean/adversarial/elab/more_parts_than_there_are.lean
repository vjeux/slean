import Lean
/-!
spec 023 FR109: the compiler puts a function's body together from a list of parts (`ToLCNF.seqToCode`). Asked for more parts
than there are, stock Lean's says so for each and takes the default part, an empty join point.
-/
open Lean Meta Elab Term Compiler LCNF
/-- A private function of another module, by its module and name. -/
elab "private% " m:ident n:ident : term => return .const (mkPrivateNameCore m.getId n.getId) []
/-- `seqToCode.go` asked for more elements than there are. -/
def go := private% Lean.Compiler.LCNF.ToLCNF Lean.Compiler.LCNF.ToLCNF.seqToCode.go
#eval show CoreM Unit from do
  for i in [0, 1, 2, 3] do
    let c : Code .pure ← (go #[] i (.return { name := `x })).run
    let mut c := c
    let mut out := #[]
    for _ in [0:9] do
      match c with
      | .jp d k => out := out.push s!"jp {d.binderName} {d.params.size}"; c := k
      | .return x => out := out.push s!"return {x.name}"; break
      | _ => out := out.push "other"; break
    IO.println s!"{i}: {out}"
