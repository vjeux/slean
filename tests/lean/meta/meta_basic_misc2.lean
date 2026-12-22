import Lean
open Lean Meta

/-! Meta.Basic's instantiateLambdaWithParamInfos (Lean's body checks isLambda but matches
forallE, so a lambda throws and a forall goes through), Meta.orElse (state restored before the
alternative) and checkpointDefEq (assignments kept on success, rolled back on failure). -/

#eval show MetaM Unit from do
  let lam := Expr.lam `x (mkConst ``Nat) (.bvar 0) .default
  try
    discard <| instantiateLambdaWithParamInfos lam #[mkNatLit 1]
    IO.println "lambda: ok"
  catch e => IO.println s!"lambda: {← e.toMessageData.toString}"
  let pi := Expr.forallE `x (mkConst ``Nat) (mkConst ``Bool) .default
  let (infos, body) ← instantiateLambdaWithParamInfos pi #[mkNatLit 1]
  IO.println s!"forall: {infos.map (·.name)} {← ppExpr body}"
  let m ← mkFreshExprMVar (mkConst ``Nat)
  let r ← Meta.orElse (do m.mvarId!.assign (mkNatLit 1); throwError "boom" : MetaM Nat) (fun _ => return 7)
  IO.println s!"orElse: {r}, assigned after: {← m.mvarId!.isAssigned}"
  let m2 ← mkFreshExprMVar (mkConst ``Nat)
  let ok ← checkpointDefEq (do m2.mvarId!.assign (mkNatLit 2); return false)
  IO.println s!"checkpoint false: {ok}, assigned: {← m2.mvarId!.isAssigned}"
  let ok ← checkpointDefEq (do m2.mvarId!.assign (mkNatLit 3); return true)
  IO.println s!"checkpoint true: {ok}, assigned: {← m2.mvarId!.isAssigned}"
