import Lean
open Lean Meta

/-! The metavariable telescopes: binder infos, the metavariables' kinds (synthetic for an
instance-implicit binder in `forallMetaTelescope*`) and the instantiated body, by structure. -/

def showTel (r : Array Expr × Array BinderInfo × Expr) : MetaM String := do
  let (mvars, bis, body) := r
  let kinds ← mvars.mapM fun m => return repr (← m.mvarId!.getKind)
  let types ← mvars.mapM fun m => do ppExpr (← instantiateMVars (← inferType m))
  return s!"{mvars.size} {bis.map repr} {kinds} {types} {body.isForall} {body.getAppFn.constName?}"

#eval show MetaM Unit from do
  let t ← inferType (mkConst ``List.map [Level.zero, Level.zero])
  IO.println (← showTel (← forallMetaTelescope t))
  IO.println (← showTel (← forallMetaTelescopeReducing t (some 2)))
  IO.println (← showTel (← forallMetaBoundedTelescope t 1))
  let t2 ← inferType (mkConst ``Nat.lt_irrefl)
  IO.println (← showTel (← forallMetaTelescopeReducing t2))
  let t3 ← inferType (mkConst ``Inhabited.default [Level.one])
  IO.println (← showTel (← forallMetaTelescope t3))
  IO.println (← showTel (← forallMetaTelescope t3 .syntheticOpaque))
  let l := mkLambda `x .default (mkConst ``Nat) (mkLambda `y .implicit (mkConst ``Nat) (mkApp2 (mkConst ``Nat.add) (.bvar 1) (.bvar 0)))
  IO.println (← showTel (← lambdaMetaTelescope l))
  IO.println (← showTel (← lambdaMetaTelescope l (some 1)))
