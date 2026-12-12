import Lean
open Lean Meta

/-! instantiateForallWithParamInfos against Lean: names, instantiated binder types and binder
infos of a dependent type, `whnf` exposing binders behind a definition, annotations cleaned up on
request, the returned body, and too many arguments. -/

def MyPi := ∀ (n : Nat), Fin (n + 1) → Nat

#eval show MetaM Unit from do
  let ty ← inferType (← mkConstWithFreshMVarLevels ``List.get)
  let (infos, body) ← instantiateForallWithParamInfos ty #[mkConst ``Nat, ← mkAppOptM ``List.nil #[mkConst ``Nat], mkNatLit 0]
  for i in infos do
    IO.println s!"{i.name} : {← ppExpr i.type} ({repr i.binderInfo})"
  IO.println s!"body has loose bvars: {body.hasLooseBVars}"
  let (infos, _) ← instantiateForallWithParamInfos (mkConst ``MyPi) #[mkNatLit 3, mkNatLit 0]
  for i in infos do
    IO.println s!"{i.name} : {← ppExpr i.type}"
  let annotated := Expr.forallE `x (mkAnnotation `foo (mkConst ``Nat)) (mkConst ``Nat) .default
  let (i1, _) ← instantiateForallWithParamInfos annotated #[mkNatLit 1] (cleanupAnnotations := true)
  let (i2, _) ← instantiateForallWithParamInfos annotated #[mkNatLit 1]
  IO.println s!"{i1[0]!.type.isMData} {i2[0]!.type.isMData}"
  try
    discard <| instantiateForallWithParamInfos (mkConst ``Nat) #[mkNatLit 1]
  catch e => IO.println s!"error: {← e.toMessageData.toString}"
