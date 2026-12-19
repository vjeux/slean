import Lean

/-! Oracle for slean-ir's IR loader: prints every IR declaration of the given `.ir` or `.olean`
files with Lean's own `toString`, in stored order. -/
open Lean

unsafe def printDecls (data : ModuleData) : IO Unit := do
  for (n, es) in data.entries do
    if n == `Lean.IR.declMapExt then
      for e in es do
        let d : Lean.IR.Decl := unsafeCast e
        IO.println (toString d)

unsafe def main (args : List String) : IO Unit := do
  for a in args do
    let f : System.FilePath := a
    if f.extension == some "ir" then
      let parts ← readModuleDataParts #[f.withExtension "ir.sig", f]
      let some (d, _) := parts[1]? | throw <| IO.userError s!"{f}: missing part"
      printDecls d
    else
      let (d, _) ← readModuleData f
      printDecls d
