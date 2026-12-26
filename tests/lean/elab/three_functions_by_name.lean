import Lean
/-!
spec 002 FR36: three functions that a program can call by name, each asked what none of Lean's own code asks: the universes of an
inductive type whose resulting one stands in its own value, the category of a name with macro scopes, and the names that a case
split gives when it's told to begin at a number that no machine word holds.
-/
open Lean Meta Elab Term Command

/-- The private constant `n` of the module `mod`, as a term. -/
elab "private% " mod:ident n:ident : term => do
  return mkConst (mkPrivateNameCore mod.getId n.getId)

/-! `levelMVarToParamAtInductives indTypes typeLMVarIds resultUniv` -/

unsafe def levels (name : String) (type : Level → Level → Expr) (u : Level → Level → Level) (assign : Bool) :
    TermElabM Unit := withoutModifyingState do
  let r ← mkFreshLevelMVar
  let v ← mkFreshLevelMVar
  let mk := private% Lean.Elab.MutualInductive Lean.Elab.Command.ResultingUniverseResult.mk
  let res := mk (u r v) (if assign then some (r.mvarId!, v) else none)
  let types := [{ name := `T, type := type r v, ctors := [{ name := `T.mk, type := .sort v }] }]
  (private% Lean.Elab.MutualInductive Lean.Elab.Command.levelMVarToParamAtInductives) types #[v.mvarId!] res
  let shown ← instantiateMVars (mkApp (.sort (.succ r)) (.sort v))
  let open? (e : Expr) := if e.hasLevelMVar then "open" else s!"{e}"
  IO.println s!"{name}: {← getLevelNames}, {open? shown.appFn!}, {open? shown.appArg!}"

#eval levels "the result's own" (fun r _ => .sort r) (fun r _ => r) true
#eval levels "with another" (fun r _ => .sort r) (fun r v => .max r v) true
#eval levels "in the type" (fun r v => .forallE `x (.sort v) (.sort r) .default) (fun r _ => .succ r) true
#eval levels "another alone" (fun r _ => .sort r) (fun _ v => v) true
#eval levels "nothing to assign" (fun r _ => .sort r) (fun r _ => r) false

/-!
`addCategoryInfo ref catName`: the declaration that `Lean.Parser.Category ++ catName` names. `++` looks at the marks of a macro's
names: this one, which only a program makes, has none of the parts that belong to them, and what's left of it is no name.
-/

declare_syntax_cat plain
run_cmd do
  for n in [`plain, `none, addMacroScope `m `plain 3, .num (.str `a "_hyg") 3] do
    let trees ← liftTermElabM do
      withEnableInfoTree true do
        addCategoryInfo (mkIdent `here) n
        return (← getInfoTrees).toArray
    let names := trees.filterMap fun
      | .node (.ofTermInfo i) _ => some i.expr.constName!
      | _ => none
    IO.println s!"{n}: {names}"

/-! `caseValues.loop` from a step of the caller's -/

def split (i : Nat) : MetaM Unit := do
  withLocalDeclD `x (mkConst ``Nat) fun x => do
    let goal ← mkFreshExprSyntheticOpaqueMVar (← mkEq x x) `main
    let values := [mkNatLit 2, mkNatLit 5]
    let gs ← (private% Lean.Meta.Match.CaseValues Lean.Meta.caseValues.loop) x.fvarId! `h true i goal.mvarId! values #[] #[]
    for g in gs do
      logInfo m!"{← g.mvarId.getTag}\n{g.mvarId}"

run_meta split 1
run_meta split (2 ^ 64 - 1)
run_meta split (2 ^ 64 + 1)
