import Lean

/-!
spec 027 FR20: under a custom `canUnfold?` predicate (`withCanUnfoldPred`, which Mathlib's
`fun_prop` sets), the native `whnf` reduces a matcher's discriminants as `whnfMatcher` does at
the reducible transparencies: `canUnfoldAtMatcher` decides (`withCanUnfoldAtMatcherPred` drops
the predicate), so a `match` on a `Fin 1` literal pattern reduces. physlib's
`EMPotential.lean` failed there: its `fun_prop` calls stuck on `ofScalarPotential.match_1`
applied to `Sum.inl 0`. At `default` the predicate still decides (Lean's `whnfMatcher` keeps it
there).
-/

open Lean Meta Elab Tactic

def CustomMatcherTest.m (f : Nat → Nat) (x : Nat) : Fin 1 ⊕ Fin 2 → Nat := fun μ =>
  match μ with
  | Sum.inl 0 => f x
  | Sum.inr _ => 0

/-- `whnfR` and `whnf` of the goal's left-hand side under custom `canUnfold?` predicates. -/
elab "whnf_custom_lhs" : tactic => withMainContext do
  let some (_, lhs, _) := (← getMainTarget).eq? | throwError "not an equation"
  let lhs ← instantiateMVars lhs
  let w ← withCanUnfoldPred (fun _ _ => pure false) (whnfR lhs)
  logInfo m!"whnfR, nothing unfolds: {w}"
  let w ← withCanUnfoldPred (fun _ i => pure (i.name == ``CustomMatcherTest.m)) (whnfR lhs)
  logInfo m!"whnfR, only m unfolds: {w}"
  let w ← withCanUnfoldPred (fun _ i => pure (i.name == ``CustomMatcherTest.m)) (whnf lhs)
  logInfo m!"whnf, only m unfolds: {w}"

example (f : Nat → Nat) (x : Nat) : CustomMatcherTest.m f x (Sum.inl 0) = f x := by
  whnf_custom_lhs
  rfl

example (f : Nat → Nat) (x : Nat) :
    (match (Sum.inl 0 : Fin 1 ⊕ Fin 2) with | Sum.inl 0 => f x | Sum.inr _ => 0) = f x := by
  whnf_custom_lhs
  rfl
