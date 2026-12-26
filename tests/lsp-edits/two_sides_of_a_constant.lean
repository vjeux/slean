-- lsp-edits: module TwoValues
-- spec 043 FR31: a constant has a private side and a public one, and a program can give them two values. An edit can
-- change the public one alone.
module
public import Lean
public meta section
-- A constant has a private side and a public one, and a program can give them two values of one type and one kind.
open Lean Elab Command Meta
elab "two_values " x:ident n:num : command => do
  let env ← getEnv
  let r ← env.addConstAsync x.getId .defn
  let value (k : Nat) : DefinitionVal := {
    name := x.getId, levelParams := [], type := mkConst ``Nat
    value := mkNatLit k, hints := .abbrev, safety := .safe }
  let v (k : Nat) := ConstantInfo.defnInfo (value k)
  r.commitConst r.asyncEnv (some (v 3)) (some (v n.getNat))
  let .ok checked := r.asyncEnv.toKernelEnv.addDecl {} (.defnDecl (value 3)) | throwError "no"
  r.commitCheckEnv (Environment.ofKernelEnv checked)
  setEnv r.mainEnv
-- lsp-edits: first version
module
public import Lean
public meta import TwoValues
public section
two_values d 3

theorem between : 1 + 1 = 2 := rfl
@[expose] def g : Fin d := (2 : Fin 3)
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
module
public import Lean
public meta import TwoValues
public section
two_values d 4

theorem between : 1 + 1 = 2 := rfl
@[expose] def g : Fin d := (2 : Fin 3)
theorem last (n : Nat) : n + 0 = n := rfl
