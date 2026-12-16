import Lean

/-!
spec 002 FR16: Lean.Compiler.LCNF.AlphaEqv's `EqvM` functions, called from Lean with their reader map:
`eqvFVar` with and without a mapping, `eqvType` through applications, `eqvTypes`/`eqvArgs` on equal
and different sizes, `eqvArg`, `eqvLetValue` (fvar, const, literal), `withFVar` and `withParams`
(identified parameters, a size mismatch), `sortAlts` (constructor alternatives by name, the default
last), `eqvAlts`, and `eqv` on a let and on cases whose alternatives come in another order.
-/

open Lean Compiler LCNF AlphaEqv

def x : FVarId := ⟨`x⟩
def y : FVarId := ⟨`y⟩
def z : FVarId := ⟨`z⟩
def ty : Expr := .const ``Nat []

def runTest : IO Unit := do
  let m : FVarIdMap FVarId := ({} : FVarIdMap FVarId).insert y x
  IO.println s!"eqvFVar: {Id.run ((eqvFVar x y).run {})} {Id.run ((eqvFVar x y).run m)} {Id.run ((eqvFVar x x).run {})}"
  IO.println s!"eqvType: {Id.run ((eqvType (.app (.fvar x) ty) (.app (.fvar y) ty)).run m)} {Id.run ((eqvType (.app (.fvar x) ty) (.app (.fvar z) ty)).run m)}"
  IO.println s!"eqvTypes: {Id.run ((eqvTypes #[.fvar x, ty] #[.fvar y, ty]).run m)} {Id.run ((eqvTypes #[.fvar x] #[.fvar y, ty]).run m)}"
  IO.println s!"eqvArg: {Id.run ((eqvArg (pu := .pure) (.fvar x) (.fvar y)).run m)} {Id.run ((eqvArg (pu := .pure) .erased (.fvar y)).run m)}"
  IO.println s!"eqvArgs: {Id.run ((eqvArgs (pu := .pure) #[.erased, .fvar x] #[.erased, .fvar y]).run m)} {Id.run ((eqvArgs (pu := .pure) #[.erased] #[]).run m)}"
  IO.println s!"eqvLetValue: {Id.run ((eqvLetValue (pu := .pure) (.fvar x #[.erased]) (.fvar y #[.erased])).run m)} {Id.run ((eqvLetValue (pu := .pure) (.const ``Nat.succ [] #[.fvar x]) (.const ``Nat.succ [] #[.fvar y])).run m)} {Id.run ((eqvLetValue (pu := .pure) (.lit (.nat 1)) (.lit (.nat 2))).run m)}"
  IO.println s!"withFVar: {Id.run ((withFVar x z (eqvFVar x z)).run {})} {Id.run ((withFVar x z (eqvFVar x y)).run {})}"
  let p1 : Param .pure := { fvarId := x, binderName := `a, type := ty, borrow := false }
  let p2 : Param .pure := { fvarId := z, binderName := `b, type := ty, borrow := false }
  IO.println s!"withParams: {Id.run ((withParams #[p1] #[p2] (eqvFVar x z)).run {})} {Id.run ((withParams #[p1] #[] (pure true)).run {})}"
  let r : Code .pure := .return x
  let alts : Array (Alt .pure) := #[.default r, .alt ``Bool.true #[] r, .alt ``Bool.false #[] r]
  IO.println s!"sortAlts: {(sortAlts alts).map fun | .alt n .. => toString n | .default .. => "default" | .ctorAlt i .. => toString i.name}"
  let d1 : LetDecl .pure := { fvarId := x, binderName := `a, type := ty, value := .const ``Nat.zero [] #[] }
  let d2 : LetDecl .pure := { fvarId := y, binderName := `b, type := ty, value := .const ``Nat.zero [] #[] }
  IO.println s!"eqv let: {Id.run ((eqv (Code.let d1 (.return x)) (Code.let d2 (.return y))).run {})} {Id.run ((eqv (Code.let d1 (.return x)) (Code.let d2 (.return x))).run {})}"
  let c1 : Code .pure := .cases ⟨``Bool, ty, x, #[.alt ``Bool.true #[] (.return x), .default (.return x)]⟩
  let c2 : Code .pure := .cases ⟨``Bool, ty, y, #[.default (.return y), .alt ``Bool.true #[] (.return y)]⟩
  IO.println s!"eqvAlts: {Id.run ((eqvAlts (pu := .pure) #[.alt ``Bool.true #[] (.return x)] #[.alt ``Bool.true #[] (.return y)]).run m)}"
  IO.println s!"eqv cases: {Id.run ((eqv c1 c2).run m)} {Id.run ((eqv c1 c2).run {})}"

#eval runTest
