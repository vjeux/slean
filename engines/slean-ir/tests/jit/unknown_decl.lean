import Lean

/-!
A call of a declaration that has no IR raises the interpreter's "unknown declaration" error when
the call runs: `callsMissing`'s IR is replaced by a body that calls `missingDecl`, which no
environment declares. `List.map` (native code) calls it through a closure, so the error unwinds
through native frames; output printed before it comes first.
-/

open Lean IR

def callsMissing (n : Nat) : Nat := n + 1

run_cmd Elab.Command.liftCoreM do
  IR.addDecl (.fdecl `callsMissing #[{ x := ⟨1⟩, borrow := false, ty := .object }] .object
    (.vdecl ⟨2⟩ .object (.fap `missingDecl #[] .anonymous) (.ret (.var ⟨2⟩))) { maxJp := 0, maxVar := 2 })

def main : IO Unit := do
  IO.println "before"
  IO.println ([1, 2].map callsMissing)
  IO.println "after"
