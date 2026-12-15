import Lean
open Lean Meta

/-! Expr.instantiateLevelParamsCore through its compiled entry (fetched with `evalConst`): a Lean
substitution applied to the universe parameters of constants and sorts, at every depth, with
parameters it leaves alone and a term without parameters. -/

def getFn (α : Type) (name : Name) : MetaM α := do
  match unsafe (← getEnv).evalConst α (← getOptions) name with
  | .ok f => pure f
  | .error e => throwError e

#eval show MetaM Unit from do
  let core ← getFn ((Name → Option Level) → Expr → Expr) ``Expr.instantiateLevelParamsCore
  let s : Name → Option Level := fun n => if n == `u then some Level.one else if n == `v then some (mkLevelMax Level.one (mkLevelParam `w)) else none
  let e := mkApp2 (mkConst ``id [mkLevelSucc (mkLevelParam `u)]) (mkSort (mkLevelIMax (mkLevelParam `v) (mkLevelParam `x))) (mkLambda `a .default (mkSort (mkLevelParam `u)) (mkBVar 0))
  IO.println s!"{core s e}"
  IO.println s!"{core s (mkConst ``Nat.zero)}"
  IO.println s!"{core (fun _ => none) e == e}"
