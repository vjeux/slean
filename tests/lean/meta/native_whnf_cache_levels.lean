import Lean

/-!
spec 027 FR43: Meta's `whnf` cache keeps what a closed term reduced to for the rest of its state,
also of a term with universe metavariables assigned since. `T` is stuck on `ax : Q ?v = Q ?w` until
`?v := ?w`, then it is `PUnit`, whose elements are equal: `whnf`, and `isDefEq` which asks it for
the elements' type, keep the first answer, and `whnfCore`, which has no cache, does not. The output
is reference Lean's.
-/

open Lean Meta

axiom Q.{u} (α : Type u) : Type
axiom ax.{v, w} : Q.{v} PUnit = Q.{w} PUnit

def ask (assignFirst newState : Bool) : MetaM Unit := do
  let v ← mkFreshLevelMVar
  let w ← mkFreshLevelMVar
  let q (u : Level) := mkApp (mkConst ``Q [u]) (mkConst ``PUnit [mkLevelSucc u])
  let ty := mkSort 1
  let motive := mkLambda `x .default ty
    (mkLambda `h .default (mkApp3 (mkConst ``Eq [2]) ty (q v) (mkBVar 0)) ty)
  let T := mkAppN (mkConst ``Eq.rec [2, 2])
    #[ty, q v, motive, mkConst ``PUnit [1], q w, mkConst ``ax [v, w]]
  withLocalDeclsDND #[(`x, T), (`y, T), (`z, T), (`w, T)] fun xs => do
    let eq i j := isDefEqGuarded xs[i]! xs[j]!
    unless assignFirst do logInfo m!"before: {← eq 0 1}, {← whnf T}, {← whnfCore T}"
    logInfo m!"{← isLevelDefEq v w}"
    if newState then resetCache
    logInfo m!"after: {← eq 0 1}, {← eq 2 3}, {← whnf T}, {← whnfCore T}"

run_meta ask false false
run_meta ask true false
run_meta ask false true
