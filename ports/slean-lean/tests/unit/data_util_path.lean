import Lean.Util.Path
open Lean

/-- For each argument, a search path: the modules in it as `leanchecker` finds them, one a line, and a line with a dot. -/
def main (args : List String) : IO Unit := do
  for arg in args do
    let sp := System.SearchPath.parse arg
    for path in ← SearchPath.findAllWithExt sp "olean" do
      if let some m ← searchModuleNameOfFileName path sp then
        IO.println (toString m)
    IO.println "."
