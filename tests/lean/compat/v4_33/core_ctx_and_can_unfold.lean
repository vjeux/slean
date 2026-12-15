import Lean

/-!
spec 036 FR5 Layer 2 (v4.33): exercises flat 16-field `Core.Context` (before `Core.Cold` split in
v4.35), `set_option` deprecation handling (2-field `OptionDeprecation` before `newName?` in v4.34),
and `Meta.Context.canUnfold?` / matcher unfolding in `whnf` & `simp`.
-/

open Lean Meta

set_option maxHeartbeats 200000 in
def checkCoreCtx : CoreM Nat := do
  let ctx ← read
  pure ctx.maxHeartbeats

#eval checkCoreCtx

-- Matcher unfolding (`canUnfoldAtMatcher` via `Meta.Context.canUnfold?` on <= v4.34).
def fMatch : Option Nat → Nat
  | none => 0
  | some n => n + 1

theorem fMatch_some (n : Nat) : fMatch (some n) = n + 1 := by
  simp [fMatch]

#check @fMatch_some
