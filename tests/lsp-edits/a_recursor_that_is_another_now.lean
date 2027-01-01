-- lsp-edits: module RawTypes
-- spec 043 FR39: a program gives the kernel an inductive type, whose recursor the kernel makes by what a definition further up unfolds to. An edit changes that one, and the command does what it did.
import Lean
open Lean Elab Command Meta
elab "declares " t:ident " over " a:ident : command => liftCoreM do
  let t := t.getId
  let field := mkApp (mkConst a.getId) (mkConst t)
  let ctor : Constructor := { name := t ++ `mk, type := mkForall `x .default field (mkConst t) }
  addDecl (.inductDecl [] 0 [{ name := t, type := mkSort 1, ctors := [ctor] }] false)
elab "minor_premises_of " t:ident " are " y:ident : command => do
  let some (.recInfo r) := (← getEnv).find? (t.getId ++ `rec) | throwError "no recursor"
  let n := r.rules.foldl (fun n r => n + r.rhs.foldConsts 0 fun c n => if c == t.getId ++ `rec then n + 1 else n) 0
  elabCommand (← `(def $y : Nat := $(quote n)))
-- lsp-edits: first version
import RawTypes
def A (α : Type) : Type := α
theorem between : 1 = 1 := rfl
declares T over A
theorem below : 2 = 2 := rfl
minor_premises_of T are found
#print found
-- lsp-edits: next version
import RawTypes
def A (α : Type) : Type := Nat
theorem between : 1 = 1 := rfl
declares T over A
theorem below : 2 = 2 := rfl
minor_premises_of T are found
#print found
