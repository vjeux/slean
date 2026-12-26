-- lsp-edits: module ThreeSides
-- spec 043 FR31: the kernel has constants of its own, and a program can give it another value than the elaborator. An
-- edit can change that one alone.
import Lean
open Lean Elab Command Meta
def of (x : Name) (k : Nat) : DefinitionVal := {
  name := x, levelParams := [], type := mkConst ``Nat, value := mkNatLit k, hints := .abbrev, safety := .safe }
-- What the elaborator finds is 3 each time, and what the kernel has is another number.
elab "in_the_kernel " x:ident n:num : command => do
  let r ← (← getEnv).addConstAsync x.getId .defn
  r.commitConst r.asyncEnv (some (.defnInfo (of x.getId 3)))
  let .ok checked := r.asyncEnv.toKernelEnv.addDecl {} (.defnDecl (of x.getId n.getNat)) | throwError "no"
  r.commitCheckEnv (Environment.ofKernelEnv checked)
  setEnv r.mainEnv
-- `t : x = n`, by reflexivity, which the kernel alone looks at.
elab "kernel_says " t:ident x:ident n:num : command => liftTermElabM do
  let (a, b) := (mkConst x.getId, mkNatLit n.getNat)
  addDecl (.thmDecl { name := t.getId, levelParams := [], type := ← mkEq a b, value := ← mkEqRefl b })
-- lsp-edits: first version
import ThreeSides
in_the_kernel d 4

theorem between : 1 + 1 = 2 := rfl
kernel_says it_is d 4
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import ThreeSides
in_the_kernel d 5

theorem between : 1 + 1 = 2 := rfl
kernel_says it_is d 4
theorem last (n : Nat) : n + 0 = n := rfl
