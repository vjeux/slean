import Lean
open Lean Meta

/-! `checkFunInfoCache` (FunInfo.lean:22) in Rust, against Lean: function info of constants
(shared through realizeValue), of a constant at universe metavariables (not shared), of a
non-constant function, with and without a maximum argument count, repeated (cached). -/

def f {α : Type u} [Inhabited α] (x : α) (n : Nat) (_h : n > 0) : α := x

def showInfo (fi : FunInfo) : MetaM String := do
  let ps := fi.paramInfo.map fun p => (p.binderInfo == .instImplicit, p.backDeps, p.isProp, p.hasFwdDeps)
  return s!"{ps} {fi.resultDeps}"

#eval show MetaM Unit from do
  IO.println (← showInfo (← getFunInfo (mkConst ``f [Level.zero])))
  IO.println (← showInfo (← getFunInfo (mkConst ``f [Level.zero])))
  IO.println (← showInfo (← getFunInfoNArgs (mkConst ``f [Level.zero]) 2))
  let u ← mkFreshLevelMVar
  IO.println (← showInfo (← getFunInfo (mkConst ``f [u])))
  IO.println (← showInfo (← getFunInfo (mkConst ``List.map [Level.zero, Level.zero])))
  let lam ← withLocalDeclD `x (mkConst ``Nat) fun x => mkLambdaFVars #[x] (mkApp2 (mkConst ``Nat.add) x x)
  IO.println (← showInfo (← getFunInfo lam))
