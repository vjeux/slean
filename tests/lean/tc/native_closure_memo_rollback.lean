import Lean

/-!
spec 023 FR84: a query with metavariables is keyed by the types of its local instances' variables
as their metavariables are assigned at the query. After the metavariable context goes back and they
are assigned otherwise, the same query is another one: `viaNat` needs `inst : C Nat`, `viaZero` an
instance at universe 0. Each answer is type correct and the output is reference Lean's.
-/

open Lean Meta

class C (α : Type) where c : Nat
class CU.{u} (α : Type u) where c : Nat
class G (β : Type) where g : Nat
instance viaNat (β : Type) [C Nat] : G β := ⟨C.c Nat⟩
instance viaZero (β : Type) [CU.{0} PUnit] : G β := ⟨CU.c PUnit.{1}⟩

/-- `G ?b` with `inst : ty`, for each way `assign` has, the context as it was before each. -/
def ask (ty : Expr) (ways : List (MessageData × MetaM Unit)) : MetaM Unit := do
  let query := mkApp (mkConst ``G) (← mkFreshExprMVar (mkSort 1))
  withLocalDecl `inst .instImplicit ty fun inst => do
    for (what, assign) in ways do
      let mctx ← getMCtx
      resetCache
      assign
      let ans ← synthInstance? query
      let ok ← ans.mapM isTypeCorrect
      logInfo m!"{what} ({← inferType inst}): {ans}, {ok}"
      setMCtx mctx

run_meta do
  let a ← mkFreshExprMVar (mkSort 1)
  let to (α : Name) := (m!"{.ofConstName α}", a.mvarId!.assign (mkConst α))
  ask (mkApp (mkConst ``C) a) [to ``Nat, to ``Bool, to ``Nat]

run_meta do
  let u ← mkFreshLevelMVar
  let to (l : Level) := (m!"{l}", assignLevelMVar u.mvarId! l)
  ask (mkApp (mkConst ``CU [u]) (mkConst ``PUnit [.succ u])) [to 0, to 1, to 0]
