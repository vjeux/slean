import Lean
/-!
spec 036 FR3, spec 023 FR79: v4.37.0's `reduceNat?` asks `checkShiftLeft` before it works `a <<< b` out, and its line in a trace has the
operator: `5 <<< 3` where the versions before say `5 op 3`. A shift that's refused has the warning and no line.
-/
open Lean Meta
set_option trace.Meta.isDefEq.whnf.reduceBinOp true
example : 5 <<< 3 = 40 := by decide
example : 1 <<< 2 + 1 = 5 := rfl
example : 40 >>> 3 = 5 := rfl
example (n : Nat) (h : n = 3 <<< 4) : n = 48 := h
example : 0 <<< 70000 = 0 := rfl
set_option shiftLeft.threshold 4 in
example : 1 <<< 4 = 16 := rfl
set_option shiftLeft.threshold 4 in
example : 1 <<< 5 = 32 := rfl
run_meta do
  for (a, b) in [(1, 3), (0, 5), (1, 65536), (1, 65537)] do
    let e := mkApp2 (mkConst ``Nat.shiftLeft) (mkRawNatLit a) (mkRawNatLit b)
    let r ← whnf e
    logInfo m!"{a} by {b}: {if r.isRawNatLit then "worked out" else "left"}"
