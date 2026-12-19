import Lean
open Lean Meta

/-! ExprDefEq's exported helpers against Lean: withImplicitConfig and withExactInstancesConfig
(transparency and configuration seen inside), isDefEqBindingDomain (binder domains unified and
class-typed binders registered as local instances for the continuation), whenUndefDo, and
ACLt's Expr.ctorWeight. -/

#eval show MetaM Unit from do
  withReducible do
    withImplicitConfig do
      IO.println s!"implicit: {repr (← getTransparency)} zetaDelta={(← getConfig).zetaDelta}"
  withExactInstancesConfig do
    IO.println s!"exact instances: {repr (← getTransparency)} proj={repr (← getConfig).proj}"
  withLocalDeclD `x (mkConst ``Nat) fun x => do
  withLocalDeclD `i (mkApp (mkConst ``Inhabited [Level.one]) (mkConst ``Nat)) fun i => do
    let ok ← isDefEqBindingDomain #[x, i] #[mkConst ``Nat, mkApp (mkConst ``Inhabited [Level.one]) (mkConst ``Nat)] do
      IO.println s!"local instances in k: {(← getLocalInstances).size}"
      return true
    IO.println s!"binding domain: {ok}"
    let bad ← isDefEqBindingDomain #[x] #[mkConst ``Bool] (return true)
    IO.println s!"mismatched domain: {bad}"
  IO.println s!"{← whenUndefDo (return .true) (return false)} {← whenUndefDo (return .false) (return true)} {← whenUndefDo (return .undef) (return true)}"
  IO.println s!"{(mkNatLit 1).ctorWeight} {(mkConst ``Nat).ctorWeight} {(Expr.bvar 0).ctorWeight} {(mkSort Level.zero).ctorWeight}"
