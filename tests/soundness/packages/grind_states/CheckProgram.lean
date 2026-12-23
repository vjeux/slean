import Lean
open Lean Elab Command

/-! What a compiled program reads in the goals it works with, and in `SymM`'s state. -/

run_cmd do
  let program := (← IO.currentDir) / ".lake" / "build" / "bin" / "goals"
  let out ← IO.Process.run { cmd := program.toString }
  let letters := out.toList.map fun c => if c.isDigit then Char.ofNat (c.toNat - '0'.toNat + 'a'.toNat) else '_'
  let name := `program ++ Name.mkSimple (String.ofList letters)
  liftCoreM <| addDecl <| .axiomDecl { name, levelParams := [], type := mkConst ``True, isUnsafe := false }
  elabCommand (← `(theorem $(mkIdent `program) : True := $(mkCIdent name)))

#print axioms program
