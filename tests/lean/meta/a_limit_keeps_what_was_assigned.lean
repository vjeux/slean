import Lean
/-!
spec 023 FR102: a limit (`maxRecDepth`, `maxHeartbeats`) that ends an `isDefEq`, a rewrite or a `simp` leaves the
metavariables assigned until then as they are. `checkpointDefEq` puts them back in its `catch`, and Lean's `catch`
lets the exception of a limit pass; only an answer `false` or another error takes them back. Code that catches a
limit (`tryCatchRuntimeEx`) and goes on without restoring the state sees it. Positive control: slean took them back
in every line where one is left (9).

The universe constraints that waited before are gone then: `checkpointDefEq` takes them out (`getResetPostponed`), and
puts them back only in its last lines and in its `catch`. A limit outside a checkpoint, or in a new depth, whose
`finally` puts them back, leaves them. (Found by `perf-meta`; positive control: with the first repair alone they stayed.)

A limit in a type class search is different: `SynthInstance.main` makes it an ordinary "failed to synthesize" error, so a
checkpoint around it puts its own comparison back, constraints included. What the question assigned before that checkpoint
stays, as the `kabstract` line at the end shows.
-/
open Lean Meta

def nat := Lean.mkConst ``Nat
opaque g : Nat → Nat → Nat
opaque g3 : Nat → Nat → Nat → Nat
opaque h : Nat → Nat
def slow : Nat → Nat → Nat | 0, m => m | n+1, m => slow n (m + 1)
/-- `h (h (… e))`. -/
def line (n : Nat) (e : Expr) : Expr := n.fold (fun _ _ e => mkApp (mkConst ``h) e) e
def g' (a b : Expr) := mkApp2 (mkConst ``g) a b
def g3' (a b c : Expr) := mkApp3 (mkConst ``g3) a b c
def slow' (x : Expr) := mkApp2 (mkConst ``slow) (mkRawNatLit 5000) x
def three := mkNatLit 3

def ask (what : String) (x : Expr → Expr → MetaM Bool) : MetaM Unit := do
  let m ← mkFreshExprMVar nat
  let k ← mkFreshExprMVar nat
  let depth := (← getMCtx).depth
  let (u, v, w) := (← mkFreshLevelMVar, ← mkFreshLevelMVar, ← mkFreshLevelMVar)
  setPostponed <| ({} : PersistentArray PostponedEntry).push
    { ref := .missing, lhs := mkLevelMax u v, rhs := mkLevelMax w (.succ v), ctx? := none }
  let r ← tryCatchRuntimeEx (do return s!"{← x m k}") fun e => do
    if e.isRuntime then return "a limit"
    return (← e.toMessageData.toString).takeWhile (· ≠ '\n') |>.toString
  let value (m : Expr) : MetaM MessageData := do
    if ← m.mvarId!.isAssigned then return m!"{← instantiateMVars m}" else return "none"
  logInfo m!"{what}: {r}; m {← value m}, k {← value k}, {(← getMCtx).depth - depth} deeper, {(← getPostponed).size} waiting"
  setPostponed {}

set_option maxRecDepth 200
run_meta withLocalDeclD `x nat fun x => withLocalDeclD `y nat fun y => do
  let (lx, ly) := (line 1000 x, line 1000 y)
  ask "isDefEq" fun m _ => isDefEq (g' m lx) (g' three ly)
  ask "isDefEq, the limit first" fun m _ => isDefEq (g' lx m) (g' ly three)
  ask "isDefEq, two assigned" fun m k => isDefEq (g3' m k lx) (g3' three x ly)
  ask "isDefEq, inside" fun m _ => isDefEq (line 20 (g' m lx)) (line 20 (g' three ly))
  ask "a checkpoint outside" fun m k => checkpointDefEq (isDefEq (g3' m k lx) (g3' three x ly))
  ask "at another depth" fun m _ => withNewMCtxDepth (isDefEq (g' m lx) (g' m ly))
  ask "whnf on the way" fun m _ => isDefEq (g' m (slow' x)) (g' three (slow' y))
  ask "no limit, false" fun m _ => isDefEq (g' m x) (g' three y)
  ask "no limit, true" fun m _ => isDefEq (g' m x) (g' three x)
  ask "a depth in a checkpoint" fun m _ => checkpointDefEq (withNewMCtxDepth (isDefEq (g' m lx) (g' m ly)))
  ask "a checkpoint in a depth" fun m _ => withNewMCtxDepth (checkpointDefEq (isDefEq (g' m lx) (g' m ly)))
  ask "whnf" fun _ _ => do discard <| whnf (slow' x); return true
  ask "inferType" fun _ _ => do discard <| inferType lx; return true
  -- (the types of the two proofs of `lx = _` are compared in a new depth)
  ask "whnf, a K-like recursor" fun _ _ => do
    let motive ← withLocalDeclD `z nat fun z => do withLocalDeclD `h (← mkEq lx z) fun h => mkLambdaFVars #[z, h] nat
    withLocalDeclD `h (← mkEq lx ly) fun h => do
      return (← whnf (mkAppN (mkConst ``Eq.rec [1, 1]) #[nat, lx, motive, three, ly, h])).isAppOf ``Eq.rec
  ask "kabstract" fun m _ => return (← kabstract (g' (g' three ly) x) (g' m lx)).hasLooseBVars
  ask "under a binder" fun m _ => isDefEq (.lam `z nat (g' m lx) .default) (.lam `z nat (g' three ly) .default)

axiom g_left (a b : Nat) : g a b = a
axiom g_three (b : Nat) : g 3 b = b
run_meta withLocalDeclD `x nat fun x => withLocalDeclD `y nat fun y => do
  let rule := mkConst ``g_left
  ask "rw" fun m _ => do
    let goal ← mkFreshExprMVar (← mkEq (g' (g' three (line 1000 y)) x) x)
    discard <| goal.mvarId!.rewrite (← goal.mvarId!.getType) (mkApp2 rule m (line 1000 x)); return true
  let ctx ← Simp.mkContext (simpTheorems := #[← ({} : SimpTheorems).addConst ``g_three]) (congrTheorems := ← getSimpCongrTheorems)
  ask "simp" fun m _ => do discard <| simp (g3' (g' m x) x (line 1000 x)) ctx; return true
  ask "simp, no limit" fun m _ => do discard <| simp (g3' (g' m x) x x) ctx; return true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200 in
run_meta withLocalDeclD `x nat fun x => withLocalDeclD `y nat fun y => do
  ask "heartbeats" fun m _ => isDefEq (g' m (slow' x)) (g' three (slow' y))

class Need (n : Nat) where run : Nat
instance [Need (n + 1)] : Need n := ⟨Need.run (n + 1)⟩
set_option synthInstance.maxHeartbeats 200 in
run_meta withLocalDeclD `x nat fun x => do
  let need : MetaM Expr := do
    let inst ← mkFreshExprMVar (some (mkApp (mkConst ``Need) (mkNatLit 0))) .synthetic
    return mkApp2 (mkConst ``Need.run) (mkNatLit 0) inst
  ask "isDefEq, a search limit" fun m _ => do isDefEq (g' m (← need)) (g' three x)
  ask "kabstract, a search limit after an assignment" fun m k => do
    return (← kabstract (g' (g' m k) (g' (← need) (mkNatLit 4))) (g' k three)).hasLooseBVars
