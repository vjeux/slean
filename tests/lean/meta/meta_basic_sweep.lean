import Lean
open Lean Meta

/-! Elaborator core's Meta.Basic sweep: configuration keys, instantiateForall/Lambda, the
inductive-predicate tests, getParamNames, sortFVarIds and the user-name lookup errors, against
Lean's own output. -/

#eval show MetaM Unit from do
  IO.println s!"{(← getConfigWithKey).key}"
  withReducible do IO.println s!"{(← getConfigWithKey).key}"
  withTransparency .all do IO.println s!"{(← getConfigWithKey).key}"
  withConfig (fun c => { c with zetaDelta := true, proj := .no, etaStruct := .none }) do
    IO.println s!"{(← getConfigWithKey).key}"

#eval show MetaM Unit from do
  IO.println s!"{← getParamNames ``Nat.add_comm} {← getParamNames ``List.map}"
  IO.println s!"{← isInductivePredicate ``Eq} {← isInductivePredicate ``Nat} {← isInductivePredicate ``And} {← isInductivePredicate ``Nat.add}"
  let e ← instantiateForall (← inferType (mkConst ``Nat.add_comm)) #[mkNatLit 1, mkNatLit 2]
  IO.println s!"{← ppExpr e}"
  try
    let _ ← instantiateForall (mkConst ``Nat) #[mkNatLit 1]
  catch ex => IO.println s!"{← ex.toMessageData.toString}"
  let l ← instantiateLambda (.lam `x (mkConst ``Nat) (.app (mkConst ``Nat.succ) (.bvar 0)) .default) #[mkNatLit 5]
  IO.println s!"{← ppExpr l}"
  try
    let _ ← instantiateLambda (mkNatLit 1) #[mkNatLit 1]
  catch ex => IO.println s!"{← ex.toMessageData.toString}"
  IO.println s!"{(← mkFunUnit (mkNatLit 3)).isLambda}"
  try
    let _ ← getFVarFromUserName `nope
  catch ex => IO.println s!"{← ex.toMessageData.toString}"

#eval show MetaM Unit from do
  withLocalDeclD `a (mkConst ``Nat) fun a => withLocalDeclD `b (mkConst ``Nat) fun b => do
    let ids ← sortFVarIds #[b.fvarId!, a.fvarId!]
    IO.println s!"{← ids.mapM fun i => return (← i.getDecl).userName}"
    IO.println s!"{← ppExpr (← getFVarFromUserName `b)}"
