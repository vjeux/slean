import Lean

/-!
spec 027 FR13: a unification of terms with metavariables may also return an answer recorded on
the same thread, keyed by the metavariable context object (their assignments, declarations and
depth). A problem whose answer hangs on an unassigned metavariable is asked again and again, then
again after the metavariable is assigned (the answer must follow the assignment, not a recorded
entry), then under a fresh metavariable context depth. The answers are reference Lean's.
-/

/-- `walk n x` unfolds `n` times to `x`: real work for the unifier. -/
def walk : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => walk n x

def pick : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | _ + 1, _, b => b

set_option maxHeartbeats 0

open Lean Meta in
#eval show MetaM Unit from do
  withLocalDeclD `a (mkConst ``Nat) fun a => do
  withLocalDeclD `b (mkConst ``Nat) fun b => do
    let m ← mkFreshExprMVar (mkConst ``Nat)
    let t := mkApp2 (mkConst ``walk) (mkNatLit 300) (mkApp3 (mkConst ``pick) m a b)
    for _ in [0:4] do
      logInfo m!"{← isDefEq t a} {← isDefEq t b}"
    -- At a deeper metavariable context depth, where `?m` cannot be assigned.
    withNewMCtxDepth do
      for _ in [0:2] do
        logInfo m!"{← isDefEq t a} {← isDefEq t b}"
    m.mvarId!.assign (mkNatLit 0)
    for _ in [0:4] do
      logInfo m!"{← isDefEq t a} {← isDefEq t b}"
