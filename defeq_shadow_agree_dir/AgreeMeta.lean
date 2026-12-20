
import Lean

abbrev MyId (α : Sort u) : Sort u := α

open Lean Meta in
#eval show MetaM Unit from do
  let nn ← mkArrow (mkConst ``Nat) (mkConst ``Nat)
  let t := mkApp (mkConst ``MyId [Level.one]) nn
  let r ← withConfig (fun c => { c with beta := false }) (whnf t)
  IO.println r.isForall

open Lean Meta in
#eval show MetaM Unit from do
  withLetDecl `n (mkConst ``Nat) (mkNatLit 1) fun n => do
    let finN := mkApp (mkConst ``Fin) n
    let m ← mkFreshExprMVar finN
    let v := mkApp (mkConst ``Fin.last) (mkNatLit 0)
    let n0 ← mkAdd n (mkNatLit 0)
    let lhs := mkApp4 (mkConst ``Prod.mk [levelZero, levelZero]) (mkConst ``Nat) finN n0 m
    let rhs := mkApp4 (mkConst ``Prod.mk [levelZero, levelZero]) (mkConst ``Nat) (← inferType v) n v
    IO.println (← withConfig (fun c => { c with zetaDelta := false }) (isDefEq lhs rhs))
