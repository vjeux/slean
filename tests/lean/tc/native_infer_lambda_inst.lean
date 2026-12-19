import Lean

/-!
spec 023 FR83: the native engine's `inferType` of a `fun` instantiates the assigned metavariables
its body's type mentions, as Meta's `mkForallFVars` does (`elimMVarDeps`): with `n : ?T` and
`?T := Nat`, `fun a b => n` has type `Fin n → Fin n → Nat`, equal to the type of the metavariable
`instDecidableEqFin`'s argument gets, so `checkTypesAndAssign` compares them without a telescope
and resolving `DecidableEq (Fin n)` takes Lean's names.
-/

open Lean Meta

/-- The names resolving `type` takes from the generator, and whether it found an instance. -/
def names (type : Expr) : MetaM (Nat × Bool) := do
  let before ← mkFreshId
  let r ← synthInstance? type
  let after ← mkFreshId
  match before, after with
  | .num _ a, .num _ b => return (b - a - 1, r.isSome)
  | _, _ => throwError "unexpected names {before} {after}"

#eval show MetaM Unit from do
  let T ← mkFreshExprMVar (mkSort Level.one)
  T.mvarId!.assign (mkConst ``Nat)
  withLocalDeclD `n T fun n => do
    let ty := mkApp (mkConst ``DecidableEq [Level.one]) (mkApp (mkConst ``Fin) n)
    IO.println s!"DecidableEq (Fin n): {← names ty}"
