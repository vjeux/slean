import Lean
/-! Every option that this Lean has, a line each: its name, its type and its default value (`oracle options`, spec 040 FR127). -/
open Lean

#eval show IO Unit from do
  for (name, decl) in (← getOptionDecls).toList do
    let (type, value) := match decl.defValue with
      | .ofBool b => ("Bool", toString b)
      | .ofNat n => ("Nat", toString n)
      | .ofInt i => ("Int", toString i)
      | .ofString s => ("String", s.quote)
      | .ofName n => ("Name", toString n)
      | .ofSyntax _ => ("Syntax", "")
    IO.println s!"{name}\t{type}\t{value}"
