import Lean

/-!
spec 027 FR12: while zeta-delta reductions are tracked (`withTrackingZetaDelta`, as `letToHave`
does to tell nondependent `let`s from dependent ones), every `whnf` and unification that unfolds
a `let` variable records it in `zetaDeltaFVarIds`, even when the variable is there already (the
set is then returned unchanged). A call that changed nothing for that reason must not stand in
for a later one that would record the variable: after the set is emptied, the same questions
report it again. The results are reference Lean's.
-/

/-- `walk n x` unfolds `n` times to `x`: real work for `whnf` on a free variable. -/
def walk : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => walk n x

set_option maxHeartbeats 0

open Lean Meta in
#eval show MetaM Unit from do
  withLetDecl `y (mkConst ``Nat) (mkNatLit 5) fun y => do
    let t := mkApp2 (mkConst ``walk) (mkNatLit 300) y
    withTrackingZetaDelta do
      for _ in [0:3] do
        logInfo m!"{← whnf t} {(← getZetaDeltaFVarIds).contains y.fvarId!}"
      for _ in [0:3] do
        -- The set emptied, the caches kept: the questions report `y` again.
        modify fun s => { s with zetaDeltaFVarIds := {} }
        logInfo m!"{← whnf t} {(← getZetaDeltaFVarIds).contains y.fvarId!}"
      for _ in [0:3] do
        logInfo m!"{← isDefEq t (mkNatLit 5)} {(← getZetaDeltaFVarIds).contains y.fvarId!}"
      for _ in [0:3] do
        modify fun s => { s with zetaDeltaFVarIds := {} }
        logInfo m!"{← isDefEq t (mkNatLit 5)} {(← getZetaDeltaFVarIds).contains y.fvarId!}"
