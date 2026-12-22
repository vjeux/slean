import Lean
open Lean Elab Command

-- What the program prints, as a declaration.
run_cmd do
  let program := (← IO.currentDir) / ".lake" / "build" / "bin" / "ways"
  let out ← IO.Process.run { cmd := program.toString }
  liftTermElabM <| addAndCompile <| .defnDecl {
    name := `printed, levelParams := [], type := mkConst ``String, value := mkStrLit out
    hints := .abbrev, safety := .safe }
theorem right : printed = "[105, 105, 105, 102, 13, 5, 52, 105, 105, 105, 13, 5, 52] 539479\n" := by native_decide
#print axioms right
