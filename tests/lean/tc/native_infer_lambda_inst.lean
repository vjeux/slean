import Lean

/-!
spec 023 FR83: the native engine's `inferType` of a `fun` instantiates the assigned metavariables
its body's type mentions, as Meta's `mkForallFVars` does (`elimMVarDeps`): with `n : ?T` and
`?T := Nat`, `fun a b => n` has type `Fin n → Fin n → Nat`, equal to the type of the metavariable
`instDecidableEqFin`'s argument gets, so `checkTypesAndAssign` compares them without a telescope.
-/

open Lean Meta

/-- What the search for `type` found, the unfoldings it counted and its steps. How many names it took
from the generator may differ (spec 001 DEC-9). -/
def search (type : Expr) : MetaM Unit := do
  let opts := diagnostics.set (← getOptions) true
  let opts := opts.setBool `trace.Meta.synthInstance true |>.setBool `trace.Meta.synthInstance.unusedArgs true
  let before := (← get).diag.unfoldCounter
  let r ← withOptions (fun _ => opts) <| synthInstance? type
  let counted := (← get).diag.unfoldCounter.foldl (init := #[]) fun out n c =>
    let c := c - (before.find? n |>.getD 0)
    if c == 0 then out else out.push s!"{n} {c}"
  logInfo m!"found {r}, unfolded {counted.qsort (· < ·)}"

#eval show MetaM Unit from do
  let T ← mkFreshExprMVar (mkSort Level.one)
  T.mvarId!.assign (mkConst ``Nat)
  withLocalDeclD `n T fun n => do
    let ty := mkApp (mkConst ``DecidableEq [Level.one]) (mkApp (mkConst ``Fin) n)
    search ty
