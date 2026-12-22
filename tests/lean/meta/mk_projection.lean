import Lean
open Lean Meta

/-! mkProjection against Lean: a direct field, a field reached through a parent structure, a
parametric structure, an unknown field and a non-structure. -/

structure A where
  x : Nat
  y : Bool

structure B extends A where
  z : Nat

structure P (α : Type) where
  val : α

def showE (x : MetaM Expr) : MetaM Unit := do
  try
    let e ← x
    IO.println s!"{← ppExpr e} : {← ppExpr (← inferType e)}"
  catch ex => IO.println s!"error: {← ex.toMessageData.toString}"

#eval show MetaM Unit from do
  withLocalDeclD `b (mkConst ``B) fun b => do
    showE (mkProjection b `z)
    showE (mkProjection b `x)
    showE (mkProjection b `toA)
    showE (mkProjection b `w)
  withLocalDeclD `p (mkApp (mkConst ``P) (mkConst ``Nat)) fun p => do
    showE (mkProjection p `val)
  showE (mkProjection (mkNatLit 3) `val)
