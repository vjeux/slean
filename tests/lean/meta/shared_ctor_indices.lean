import Lean
open Lean Meta

/-! withSharedCtorIndices against Lean: for a constructor of an indexed family, the fields that
occur in the result type are shared and the others get primed copies; the indices, the fields
and the second application's fields are passed on. -/

inductive Vec (α : Type) : Nat → Type where
  | nil : Vec α 0
  | cons (a : α) {n : Nat} (v : Vec α n) : Vec α (n + 1)

def showShared (ctor : Expr) : MetaM Unit := do
  withSharedCtorIndices ctor fun acc indices zs zs2 => do
    IO.println s!"copies: {← acc.mapM ppExpr}"
    IO.println s!"indices: {← indices.mapM ppExpr}"
    IO.println s!"fields: {← zs.mapM ppExpr}"
    IO.println s!"second: {← zs2.mapM ppExpr}"

#eval show MetaM Unit from do
  showShared (mkApp (mkConst ``Vec.cons) (mkConst ``Nat))
  showShared (mkApp (mkConst ``Vec.nil) (mkConst ``Nat))
  showShared (← mkConstWithFreshMVarLevels ``List.cons)
