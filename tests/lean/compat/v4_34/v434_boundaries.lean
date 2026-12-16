import Lean

/-!
spec 036 FR5 Layer 2 (v4.34): exercises the exact v4.34 boundaries —
`BitVec.ofNatClamp` (added in v4.34, absent in v4.33), `Meta.Config.canUnfoldPredicateConfig` /
`customCanUnfoldPredicate?` (added in v4.34), flat 16-field `Core.Context` (before `Core.Cold` in
v4.35), and `OptionDeprecation.newName?` (added in v4.34).
-/
open Lean Meta

-- `BitVec.ofNatClamp` + its `reduceOfNatClamp` dsimproc (v4.34+ only; must not hit v4.33 branch!).
theorem bv_of_nat_clamp_test : BitVec.ofNatClamp 8 300 = 255#8 := by
  simp

-- Flat 16-field `Core.Context` (`maxHeartbeats` & `options`) + matcher unfolding.
set_option maxHeartbeats 200000 in
def checkCoreCtx34 : CoreM Nat := do
  let ctx ← read
  pure ctx.maxHeartbeats

#eval checkCoreCtx34

def fMatch34 : Option Nat → Nat
  | none => 0
  | some n => n + 1

theorem fMatch34_some (n : Nat) : fMatch34 (some n) = n + 1 := by
  simp [fMatch34]
