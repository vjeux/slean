import Lean
/-!
`MVarId.cleanup` follows a local definition's value only through `LocalDecl.value?`, whose
`allowNondep := false` default gives none for a nondependent `let`. So a variable mentioned only
by a nondependent `let`'s value is not kept (Lean/Meta/Tactic/Cleanup.lean, `addDeps` and
`collectPropsStep`), while a dependent `let`'s value keeps it. Mathlib's `congr!` failed with
"unknown free variable" when the Rust port followed every `let` value.

spec 001 FR1: same messages (the cleaned-up goal printed below).
-/
open Lean Meta Elab Tactic

/-- Adds `x : Nat := y` (nondependent when `nondep`), cleans up a goal `x = x`, prints it. -/
def cleanupWithLet (nondep : Bool) : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let some y := (← getLCtx).findFromUserName? `y | throwError "no y"
    withLetDecl `x (mkConst ``Nat) y.toExpr (nondep := nondep) fun x => do
      let m ← mkFreshExprSyntheticOpaqueMVar (← mkEq x x)
      let m' ← m.mvarId!.cleanup
      logInfo m!"{MessageData.ofGoal m'}"

elab "cleanup_nondep_let" : tactic => cleanupWithLet true
elab "cleanup_dep_let" : tactic => cleanupWithLet false

example (y : Nat) (hy : y = 5) (z : Nat) : True := by
  cleanup_nondep_let
  cleanup_dep_let
  trivial
