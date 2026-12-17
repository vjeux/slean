import Lean

/-!
spec 036 FR5 Layer 2 (v4.33, v4.34): up to v4.34 `simprocCore` (and `dsimprocCore`) keeps going
after a simproc rewrites a term without finishing (`.continue (some r)`): the remaining
candidates, selected for the original term, run on the rewritten one in the same call
(Lean/Meta/Tactic/Simp/Simproc.lean). From v4.35 the first rewrite ends the call. Here `seenS`
and `seenD` log every term they are handed: up to v4.34 they also see `g 1`, which the earlier
simproc made of `f 1`. Byte-identical against stock v4.33.1 and v4.34.1, and against stock v4.35.0
and v4.36.0, where they see only `f 1`.
-/

open Lean Meta Simp

def f (n : Nat) : Nat := n
def g (n : Nat) : Nat := n

simproc toG (f _) := fun e => do
  let_expr f x ← e | return .continue
  return .continue (some { expr := mkApp (mkConst ``g) x })

simproc seenS (f _) := fun e => do
  logInfo m!"seenS {e}"
  return .continue

example : f 1 = 1 := by simp only [toG, seenS, g]

dsimproc toGD (f _) := fun e => do
  let_expr f x ← e | return .continue
  return .continue (some (mkApp (mkConst ``g) x))

dsimproc seenD (f _) := fun e => do
  logInfo m!"seenD {e}"
  return .continue

example : f 1 = 1 := by dsimp only [toGD, seenD, g]
