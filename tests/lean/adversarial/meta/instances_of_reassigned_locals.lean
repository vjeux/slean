-- check-output
import Lean
/-!
Adversarial Meta test (spec 006 FR16, spec 027 FR26, spec 003 FR16): `Sym.synthInstanceMeta?` asked for
an instance among local ones whose types hold assigned metavariables, in metavariable contexts made and
freed again and again. The search itself changes the assignments, so that those the question came
with can be freed, and another context's made where they were: slean gave it the first one's answer, an
instance of another type than the one asked for (`Inhabited Bool` for `Inhabited Nat`), 1,526 to 1,574 times
in 4,800.
-/
open Lean Meta

namespace InstancesOfReassignedLocals

def inh (t : Expr) : Expr := mkApp (mkConst ``Inhabited [1]) t

/-- The metavariable context `base` with `?a := ?b` and `?b := t`, made anew. -/
@[noinline] def assigned (base : MetavarContext) (a b : MVarId) (t : Expr) : MetaM MetavarContext := do
  setMCtx base
  a.assign (.mvar b)
  b.assign t
  getMCtx

/-- One question, in a `MetaM` state of its own: the type of the instance found. -/
@[noinline] def ask (lctx : LocalContext) (li : LocalInstances) (mctx : MetavarContext) (ty : Expr) :
    CoreM (Option Expr) := do
  let act : MetaM (Option Expr) := do
    let some e ← Sym.synthInstanceMeta? ty | return none
    return some (← instantiateMVars (← inferType e))
  act.run' { lctx, localInstances := li } { mctx }

/-- 16 contexts with `?b := t`, all alive while each is asked about, then all freed: how many answers
had another type than the one asked for. -/
@[noinline] def batch (lctx : LocalContext) (li : LocalInstances) (base : MetavarContext) (a b : MVarId)
    (t ty : Expr) : MetaM Nat := do
  let cs ← (Array.range 16).mapM fun _ => assigned base a b t
  setMCtx base
  let mut wrong := 0
  for c in cs do
    if let some found ← ask lctx li c ty then
      if found != ty then wrong := wrong + 1
  return wrong

def run : MetaM Unit := do
  let a ← mkFreshExprMVar (mkSort 1) (userName := `a)
  let b ← mkFreshExprMVar (mkSort 1) (userName := `b)
  let (a, b) := (a.mvarId!, b.mvarId!)
  withLocalDecl `inst .instImplicit (inh (.mvar a)) fun _ => do
    let (lctx, li, base) := (← getLCtx, ← getLocalInstances, ← getMCtx)
    let mut wrong := 0
    for i in [0:300] do
      -- `?b` is `Nat` in even rounds (the local instance fits), `Bool` in odd ones (it does not)
      let t := if i % 2 == 0 then mkConst ``Nat else mkConst ``Bool
      wrong := wrong + (← batch lctx li base a b t (inh (mkConst ``Nat)))
    IO.println s!"{wrong} of 4800 answers have another type than the one asked for"

end InstancesOfReassignedLocals

#eval InstancesOfReassignedLocals.run
