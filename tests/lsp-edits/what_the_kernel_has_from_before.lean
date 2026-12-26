-- lsp-edits: module FromBefore
-- spec 043 FR31: a program can keep a kernel environment and give it back with another value for a constant that was
-- there before the edited command.
import Lean
open Lean Elab Command Meta
initialize keep : EnvExtension (Option Kernel.Environment) ← registerEnvExtension (pure none)
def of (x : Name) (k : Nat) : DefinitionVal := {
  name := x, levelParams := [], type := mkConst ``Nat, value := mkNatLit k, hints := .abbrev, safety := .safe }
elab "keep_it" : command => modifyEnv fun env => keep.setState env (some env.toKernelEnv)
elab "number " x:ident n:num : command => liftCoreM <| addDecl (.defnDecl (of x.getId n.getNat))
-- `a` was there before: the kernel gets another number for it, and `x` is new.
elab "another_in_the_kernel " a:ident n:num x:ident : command => do
  let some k := keep.getState (← getEnv) | throwError "nothing was kept"
  let r ← (← getEnv).addConstAsync x.getId .defn
  r.commitConst r.asyncEnv (some (.defnInfo (of x.getId 3)))
  let .ok k := k.addDecl {} (.defnDecl (of a.getId n.getNat)) | throwError "no"
  let .ok k := k.addDecl {} (.defnDecl (of x.getId 3)) | throwError "no"
  r.commitCheckEnv (Environment.ofKernelEnv k)
  setEnv r.mainEnv
elab "kernel_says " t:ident x:ident n:num : command => liftTermElabM do
  let (a, b) := (mkConst x.getId, mkNatLit n.getNat)
  addDecl (.thmDecl { name := t.getId, levelParams := [], type := ← mkEq a b, value := ← mkEqRefl b })
-- lsp-edits: first version
import FromBefore
keep_it
number a 3
another_in_the_kernel a 4 x

theorem between : 1 + 1 = 2 := rfl
kernel_says it_is a 4
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import FromBefore
keep_it
number a 3
another_in_the_kernel a 5 x

theorem between : 1 + 1 = 2 := rfl
kernel_says it_is a 4
theorem last (n : Nat) : n + 0 = n := rfl
