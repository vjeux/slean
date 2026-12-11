import Lean

/-!
spec 002 FR16: MonoTypes' getParamTypes, getParamTypes.go and toMonoType.visitApp called from
Lean (the private ones through `evalConst`): a type constructor applied to a type (`List Nat`),
`lcErased`, a trivial structure (`Subtype` is its field's type) and a non-constant head (`lcAny`).
-/

open Lean Compiler LCNF

def priv (n : Name) : Name := mkPrivateNameCore `Lean.Compiler.LCNF.MonoTypes n

#eval show CoreM Unit from do
  let nat : Expr := .const ``Nat []
  let ty : Expr := .forallE `a nat (.forallE `b (.const ``Bool []) nat .default) .default
  IO.println s!"getParamTypes: {getParamTypes ty}"
  let go ← unsafe evalConst (Expr → Array Expr → Array Expr) (priv `Lean.Compiler.LCNF.getParamTypes.go)
  IO.println s!"getParamTypes.go: {go ty #[.const ``String []]}"
  let visitApp ← unsafe evalConst (Expr → Array Expr → CoreM Expr) (priv `Lean.Compiler.LCNF.toMonoType.visitApp)
  IO.println s!"visitApp List: {← visitApp (.const ``List [Level.zero]) #[nat]}"
  IO.println s!"visitApp lcErased: {← visitApp (.const ``lcErased []) #[]}"
  let p : Expr := .lam `x nat (.const ``True []) .default
  IO.println s!"visitApp Subtype: {← visitApp (.const ``Subtype [Level.one]) #[nat, p]}"
  IO.println s!"visitApp bvar head: {← visitApp (.bvar 0) #[nat]}"
