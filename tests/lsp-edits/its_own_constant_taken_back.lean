-- lsp-edits: module ConstantTakenBack
-- spec 043 FR31: a command says that it added a constant which was there before it, or adds one of that name to an
-- environment of its own, takes that back, and asks for the constant's proof: the one above it.
import Lean
open Lean Elab Command
elab "proof_after_taking_back " y:ident x:ident : command => do
  let before ← getEnv
  modifyEnv (·.registerConstAdded x.getId)
  setEnv before
  let v := match (← getEnv).find? x.getId with | some (.thmInfo t) => s!"{t.value.isAppOf ``Eq.refl}" | _ => "?"
  elabCommand (← `(def $y : String := $(quote v)))
elab "proof_beside_its_own " y:ident x:ident : command => do
  let other ← mkEmptyEnvironment
  let before ← getEnv
  setEnv other
  liftCoreM <| addDecl (.axiomDecl { name := x.getId, levelParams := [], type := mkSort 0, isUnsafe := false })
  setEnv before
  let v := match (← getEnv).find? x.getId with | some (.thmInfo t) => s!"{t.value.isAppOf ``Eq.refl}" | _ => "?"
  elabCommand (← `(def $y : String := $(quote v)))
-- lsp-edits: first version
import ConstantTakenBack
theorem above : 1 + 1 = 2 := @Eq.refl Nat 2
theorem between : 1 + 1 = 2 := rfl
proof_after_taking_back found above
theorem it_is : found = "true" := rfl
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import ConstantTakenBack
theorem above : 1 + 1 = 2 := id (@Eq.refl Nat 2)
theorem between : 1 + 1 = 2 := rfl
proof_after_taking_back found above
theorem it_is : found = "true" := rfl
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import ConstantTakenBack
theorem above : 1 + 1 = 2 := @Eq.refl Nat 2
theorem between : 1 + 1 = 2 := rfl
proof_beside_its_own found above
theorem it_is : found = "true" := rfl
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import ConstantTakenBack
theorem above : 1 + 1 = 2 := id (@Eq.refl Nat 2)
theorem between : 1 + 1 = 2 := rfl
proof_beside_its_own found above
theorem it_is : found = "true" := rfl
theorem last (n : Nat) : n + 0 = n := rfl
