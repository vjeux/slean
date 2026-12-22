import Lean
open Lean Meta

/-! spec 001 FR5: allocations charge heartbeats as they do in Lean, so a walk must not allocate
per node where Lean does not. `getMVars` (slean's `collect_mvars`) swaps its visited set out with
an empty `Std.HashSet` per node it visits. That placeholder was a fresh 16-bucket set (two objects)
each time, so slean charged about twice Lean's heartbeats on deep terms (measured on `succⁿ ?m`:
Lean about n, slean about 2n). `{}` is now one shared object, as in compiled Lean.

Each case prints whether the heartbeats `getMVars` uses on an `n`-deep tower stay within a quarter
above one per node. -/

/-- `Nat.succ (Nat.succ (… e))`, `n` deep. -/
def succTower : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e => mkApp (mkConst ``Nat.succ) (succTower n e)

#eval show MetaM Unit from do
  let m ← mkFreshExprMVar (mkConst ``Nat)
  for n in [1000, 4000] do
    let e := succTower n m
    let h0 ← IO.getNumHeartbeats
    let ms ← getMVars e
    let h1 ← IO.getNumHeartbeats
    IO.println s!"getMVars {n}: {ms.size} mvar, within Lean's charge: {decide (h1 - h0 ≤ n + n / 4)}"
