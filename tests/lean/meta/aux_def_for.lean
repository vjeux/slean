import Lean
open Lean Meta

/-! mkAuxDefinitionFor against Lean: an auxiliary definition at the value's inferred type (head
beta reduced), abstracted over the local variables it uses, compiled and evaluable. -/

#eval show MetaM Unit from do
  let v ← mkAppM ``Nat.add #[mkNatLit 2, mkNatLit 3]
  let e ← mkAuxDefinitionFor `myAux1 v
  IO.println s!"{← ppExpr e} : {← ppExpr (← inferType e)}"
  withLocalDeclD `n (mkConst ``Nat) fun n => do
    let v ← mkAppM ``Nat.mul #[n, mkNatLit 2]
    let e ← mkAuxDefinitionFor `myAux2 v
    IO.println s!"{← ppExpr e} : {← ppExpr (← inferType e)}"
  let v := mkApp (.lam `x (mkConst ``Nat) (mkConst ``Nat) .default) (mkNatLit 0)
  let e ← mkAuxDefinitionFor `myAux3 (.lam `y v (.bvar 0) .default)
  IO.println s!"{← ppExpr e} : {← ppExpr (← inferType e)}"

#eval myAux1
#eval myAux2 21
#print myAux2
