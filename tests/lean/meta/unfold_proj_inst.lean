import Lean
open Lean Meta

/-! spec 001 FR1: `unfoldProjInst?` unfolds an application of a class projection (`getProjectionFnInfo?`
says `fromClass`) whose instance reduces to a constructor, and leaves structure projections, plain
definitions and stuck instances alone: imported and local classes and structures, against Lean.
slean reads `projectionFnInfoExt` in place for the check. -/

class Shape (α : Type) where
  area : α → Nat
  name : String

structure Sq where
  side : Nat

instance : Shape Sq where
  area s := s.side * s.side
  name := "square"

def showUnfold (e : MetaM Expr) : MetaM Unit := do
  let e ← e
  match ← unfoldProjInst? e with
  | some r => IO.println s!"{← ppExpr e} ~> {← ppExpr r}"
  | none => IO.println s!"{← ppExpr e}: none"

#eval show MetaM Unit from do
  let nat := mkConst ``Nat
  -- an imported class projection with a constructor instance
  showUnfold (mkAppM ``HAdd.hAdd #[mkNatLit 1, mkNatLit 2])
  showUnfold (mkAppM ``Add.add #[mkNatLit 1, mkNatLit 2])
  -- an imported structure projection: not from a class
  showUnfold (mkAppM ``Prod.fst #[← mkAppM ``Prod.mk #[mkNatLit 1, mkNatLit 2]])
  -- a plain definition
  showUnfold (mkAppM ``Nat.succ #[mkNatLit 1])
  -- local class projections
  let sq ← mkAppM ``Sq.mk #[mkNatLit 3]
  showUnfold (mkAppOptM ``Shape.area #[mkConst ``Sq, none, sq])
  showUnfold (mkAppOptM ``Shape.name #[mkConst ``Sq, none])
  -- a local structure projection
  showUnfold (mkAppM ``Sq.side #[sq])
  -- a class projection over an instance variable: stuck
  withLocalDeclD `inst (← mkAppM ``Shape #[nat]) fun i => do
    showUnfold (pure (mkAppN (mkConst ``Shape.name) #[nat, i]))
