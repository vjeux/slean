import Lean

/-!
spec 023 FR83: the native engine's `mkLambdaFVars` keeps an assigned universe metavariable of a
binder type as Meta's `elimMVarDeps` does, which instantiates expression metavariables only: the
`fun` it assigns has a metavariable, so Meta's `inferType` cache does not answer for it and every
`checkTypesAndAssign` of it takes the telescope's name. Resolving `HasShape PEmpty` makes the
subgoal `AllShapes.{?w}` (`?w := 0`), a `∀ J`; each of its two instances assigns
`?J := fun (J : Type ?w) => J`.
-/

open Lean Meta

universe w

class HasShape (J : Type w) : Prop

abbrev AllShapes : Prop := ∀ (J : Type w), HasShape J

instance shapeOfAll [AllShapes.{w}] (J : Type w) : HasShape J := ⟨⟩

instance shapeOfAll' [AllShapes.{w}] (J : Type w) : HasShape J := ⟨⟩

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
  search (mkApp (mkConst ``HasShape [0]) (mkConst ``PEmpty [1]))
