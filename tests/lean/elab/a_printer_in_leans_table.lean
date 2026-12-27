/-!
spec 023 FR135: a module that's imported can put its own formatter of identifiers into Lean's table of builtin ones. It prints the
names of a hint whose error is dropped, too.
-/

def dir : System.FilePath := "a_printer_in_leans_table_dir"

def own : String := "import Lean
open Lean PrettyPrinter
def own : Formatter := do
  let stx ← Syntax.MonadTraverser.getCur
  addTrace `own m!\"{stx.getId}\"
  Formatter.identNoAntiquot.formatter
initialize KeyedDeclsAttribute.addBuiltin formatterAttribute `ident `own own
"

def uses : String := "import Own
inductive Stmt where
  | one (n : Nat)
  | block (l : List Stmt)
example : List Stmt := [.one 1] ++ [.one 2]
"

def lean (args : Array String) : IO Unit := do
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args
    env := #[("LEAN_PATH", some dir.toString)]
  }
  IO.println s!"exit {out.exitCode}\n{out.stdout}{out.stderr}"

#eval show IO Unit from do
  IO.FS.createDirAll dir
  IO.FS.writeFile (dir / "Own.lean") own
  IO.FS.writeFile (dir / "Uses.lean") uses
  lean #["-o", (dir / "Own.olean").toString, (dir / "Own.lean").toString]
  lean #[(dir / "Uses.lean").toString]
