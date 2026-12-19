import Lean
open Lean Meta Elab Term

/-! MetaM.toIO and withLocalDeclNoLocalInstanceUpdate through their compiled entries (fetched
with `evalConst`): a MetaM action run in IO from the current Core context and state, its
results reshaped, an error as an IO user error; and a local declaration of class type that does
not become a local instance. -/

def getFn (α : Type) (name : Name) : MetaM α := do
  match unsafe (← getEnv).evalConst α (← getOptions) name with
  | .ok f => pure f
  | .error e => throwError e

#eval show MetaM Unit from do
  let toIO ← getFn (Unit → MetaM String → Core.Context → Core.State → Meta.Context → Meta.State → IO (String × Core.State × Meta.State)) ``MetaM.toIO
  let ctxCore ← readThe Core.Context
  let sCore ← getThe Core.State
  let (a, s1, s2) ← toIO () (do
    let m ← mkFreshExprMVar (Lean.mkConst ``Nat)
    m.mvarId!.assign (mkNatLit 7)
    return s!"value {(← instantiateMVars m).nat?}") ctxCore sCore {} {}
  IO.println s!"{a}; mvars {s2.mctx.decls.toList.length}; ngen advanced {decide (s1.ngen.idx > sCore.ngen.idx)}"
  match ← (toIO () (throwError "boom") ctxCore sCore {} {}).toBaseIO with
  | .ok _ => IO.println "no error"
  | .error e => IO.println s!"io error: {e}"
  let noInst ← getFn (Unit → Name → BinderInfo → Expr → (Expr → MetaM String) → MetaM String) ``withLocalDeclNoLocalInstanceUpdate
  let inh ← mkAppM ``Inhabited #[Lean.mkConst ``Nat]
  IO.println (← noInst () `h .instImplicit inh fun h => do
    return s!"{← h.fvarId!.getUserName} {repr (← h.fvarId!.getDecl).binderInfo} insts {(← getLocalInstances).size}")
  IO.println (← withLocalDecl `h .instImplicit inh fun _ => do return s!"withLocalDecl insts {(← getLocalInstances).size}")
