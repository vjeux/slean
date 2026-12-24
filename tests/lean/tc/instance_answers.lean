import Lean
open Lean Meta Elab Command
/-! spec 023 FR83: the outermost instance query and the ones inside a unification, a reduction or an elaboration are
prepared, looked up and answered in one place. Here: what they do where an answer fails its check, where a query isn't one,
and what they leave behind. -/

def report (what : String) (x : MetaM α) (shown : α → MetaM MessageData) : MetaM Unit := do
  let before := (← get).cache.synthInstance.raw.toList.length
  try
    logInfo m!"{what}: {← shown (← x)}"
  catch ex => logInfo m!"{what} throws {ex.toMessageData}"
  logInfo m!"  {(← get).cache.synthInstance.raw.toList.length - before} new keys"

/-! An answer whose parts need a universe metavariable to be two levels: each part's search assigns it in a context of its
own, and the check of the whole throws. -/
class E.{v} (n : Nat) where
  c : Sort v → Nat
class P1 (n : Nat) where
class P2 (n : Nat) where
class P3 (n : Nat) where
  x : Nat
instance i1 [E.{1} n] : P1 n := {}
instance i2 [E.{2} n] : P2 n := {}
instance i3 [P1 n] [P2 n] : P3 n := ⟨n⟩

/-- `k` with `n : Nat` and `[e : E.{?v} n]`. -/
def under (k : Expr → Expr → MetaM Unit) : MetaM Unit := do
  let v ← mkFreshLevelMVar
  withLocalDeclD `n (mkConst ``Nat) fun n =>
    withLocalDecl `e .instImplicit (mkApp (mkConst ``E [v]) n) fun _ => do
      k n (mkApp (mkConst ``P3) n)
      logInfo m!"  the universe: {(← instantiateLevelMVars v).hasMVar}"

run_meta do
  under fun _ ty => do
    for _ in [0:2] do report "synthInstance?" (synthInstance? ty) (return m!"{·}")
  under fun _ ty => report "trySynthInstance" (trySynthInstance ty) (return m!"{· matches .some _}")
  under fun _ ty => report "synthInstance" (synthInstance ty) (return m!"{·}")
  under fun n ty => do
    let m ← mkFreshExprMVar ty .synthetic
    -- (only that it throws: the message's types name a universe that `isDefEq` takes back)
    report "isDefEq" (tryCatch (isDefEq (mkApp2 (mkConst ``P3.x) n m) n) fun _ => throwError "it") (return m!"{·}")
    logInfo m!"  assigned: {← m.mvarId!.isAssigned}"
  under fun _ ty => do
    let m ← mkFreshExprMVar ty .synthetic
    report "synthPending" (Meta.synthPending m.mvarId!) (return m!"{·}")
    logInfo m!"  assigned: {← m.mvarId!.isAssigned}"
  under fun n ty => do
    let m ← mkFreshExprMVar ty .synthetic
    report "whnf" (withReducibleAndInstances <| whnf (mkApp2 (mkConst ``P3.x) n m)) (return m!"{·.getAppFn}")
    logInfo m!"  assigned: {← m.mvarId!.isAssigned}"
  under fun n _ => do
    report "elabTerm" (Elab.Term.TermElabM.run' do
      Elab.Term.elabTermEnsuringType (← `(P3.x $(← Elab.Term.exprToSyntax n))) (mkConst ``Nat)) (return m!"{·}")

/-! Queries that aren't any. -/
class Out (α : Type) (β : outParam Type) where
instance : Out Nat Bool := {}
run_meta do
  let nat := mkConst ``Nat
  let out := mkConst ``Out
  let types : List (String × Expr) := [
    ("no class", nat), ("not a type", mkNatLit 3), ("no arguments", out), ("too few", mkApp out nat),
    ("too many", mkApp3 out nat nat nat), ("an output that isn't the instance's", mkApp2 out nat nat),
    ("under binders", ← mkArrow nat (mkApp2 out nat (mkConst ``Bool))), ("no declaration", mkApp (mkConst `Nowhere) nat),
    ("no declaration below", mkApp2 out (mkConst `nowhere) nat)]
  for (what, ty) in types do
    report what (synthInstance? ty) (return m!"{·}")
    let m ← mkFreshExprMVar ty .synthetic
    report "  pending" (Meta.synthPending m.mvarId!) (return m!"{·}")
  report "nobody's" (Meta.synthPending ⟨`nobody⟩) (return m!"{·}")
  report "a value already" (do
    let m ← mkFreshExprMVar (mkApp2 out nat (mkConst ``Bool)) .synthetic
    m.mvarId!.assign (← mkSorry (← m.mvarId!.getType) false)
    Meta.synthPending m.mvarId!) (return m!"{·}")

/-! `maxResultSize?`, given and the option's: another key. -/
class Deep (n : Nat) where
instance : Deep 0 := {}
instance [Deep n] : Deep (n + 1) := {}
run_meta do
  let ty := mkApp (mkConst ``Deep) (mkRawNatLit 3)
  for size in [some 0, some 1, some 4, none, some 4] do
    report s!"at most {size}" (synthInstance? ty size) (return m!"{·}")
  withOptions (synthInstance.maxSize.set · 2) do
    report "option" (synthInstance? ty) (return m!"{·}")

/-! An answer that's kept and found again, checked against another search (`checkCacheHits`) where it's asked for in a
unification: an entry that isn't true any more is reported there too. -/
class Which where
  n : Nat
@[instance_reducible] def one : Which := ⟨1⟩
@[instance_reducible] def two : Which := ⟨2⟩
set_option debug.synthInstance.checkCacheHits true
#guard_panic in
run_meta do
  let ask : MetaM Unit := do
    let m ← mkFreshExprMVar (mkConst ``Which) .synthetic
    let r ← withReducibleAndInstances <| isDefEq (mkApp (mkConst ``Which.n) m) (mkNatLit 7)
    logInfo m!"{r} {← instantiateMVars m}"
  let s ← (Core.saveState : CoreM _)
  liftCommandElabM <| elabCommand (← `(attribute [instance] one))
  ask
  (s.restore : CoreM Unit)
  liftCommandElabM <| elabCommand (← `(attribute [instance] two))
  ask
