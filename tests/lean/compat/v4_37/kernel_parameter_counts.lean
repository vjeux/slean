import Lean
open Lean

/-! spec 014 FR78: an inductive declaration's parameter count, which only a metaprogram can make
large. Lean v4.37.0's kernel reads it whole and refuses only what is no scalar, where it checks
the constructors' occurrences: after the declaration's metavariables, before it counts the
binders. Up to v4.36.0 it cut the count to 32 bits, so there is no shared form of this file. -/

private def addInductive (name : Name) (numParams : Nat) (type : Expr)
    (ctors : List Constructor) : CoreM Unit := do
  let decl := Declaration.inductDecl [] numParams [{ name, type, ctors }] false
  let env ← ofExceptKernelException ((← getEnv).addDeclCore 0 0 decl none)
  IO.println s!"{name}: accepted with numParams = {(env.find? name).get!.inductiveVal!.numParams}"

-- the controls: no parameter, and one the type holds
#eval addInductive `Control 0 (mkSort 1) []
#eval addInductive `Held 1 (.forallE `x (mkSort 1) (mkSort 1) .default)
  [{ name := `Held.mk, type := .forallE `x (mkSort 1) (mkApp (mkConst `Held) (.bvar 0)) .default }]
-- counts a type of no binders, and of one, cannot hold
#eval addInductive `Wide31 4294967295 (mkSort 1) []
#eval addInductive `Wide32 4294967296 (mkSort 1) []
#eval addInductive `Wide32' 4294967297 (.forallE `x (mkSort 1) (mkSort 1) .default) []
#eval addInductive `Wide62 9223372036854775807 (mkSort 1) []
-- no scalar: refused before the binders are counted, whatever the constructors hold
#eval addInductive `Big63 9223372036854775808 (mkSort 1) []
#eval addInductive `Big64 18446744073709551616 (mkSort 1) []
#eval addInductive `BigCtor 9223372036854775808 (mkSort 1)
  [{ name := `BigCtor.mk, type := mkConst `BigCtor }]
-- a constructor's occurrence is checked before the binders, at a count that is a scalar
#eval addInductive `Occ 4294967296 (mkSort 1) [{ name := `Occ.mk, type := mkConst `Occ }]
#eval addInductive `OccApp 4294967296 (mkSort 1)
  [{ name := `OccApp.mk, type := mkApp (mkConst `OccApp) (mkSort 1) }]
-- and a metavariable before either, at every size
#eval addInductive `Meta32 4294967296 (mkMVar ⟨`x⟩) []
#eval addInductive `Meta63 9223372036854775808 (mkMVar ⟨`x⟩) []
-- an empty block, whose count is checked first only when it is no scalar
#eval show CoreM Unit from do
  let decl := Declaration.inductDecl [] 4294967296 [] false
  discard <| ofExceptKernelException ((← getEnv).addDeclCore 0 0 decl none)
#eval show CoreM Unit from do
  let decl := Declaration.inductDecl [] 9223372036854775808 [] false
  discard <| ofExceptKernelException ((← getEnv).addDeclCore 0 0 decl none)
