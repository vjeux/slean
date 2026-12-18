import Lean

/-!
spec 020 FR10: the native engine's `mkLambdaFVars` keeps an assigned universe metavariable of a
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

/-- The names resolving `type` takes from the generator, and whether it found an instance. -/
def names (type : Expr) : MetaM (Nat × Bool) := do
  let before ← mkFreshId
  let r ← synthInstance? type
  let after ← mkFreshId
  match before, after with
  | .num _ a, .num _ b => return (b - a - 1, r.isSome)
  | _, _ => throwError "unexpected names {before} {after}"

#eval show MetaM Unit from do
  IO.println s!"HasShape PEmpty: {← names (mkApp (mkConst ``HasShape [0]) (mkConst ``PEmpty [1]))}"
