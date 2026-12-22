import Lean.Elab.Tactic
/-!
spec 001 FR3, spec 023 FR54: E-matching a universe-polymorphic ground pattern argument runs
`isDefEq` under `withoutModifyingMCtx`, which puts back both the metavariable context and
`Meta.Cache`. The port put back only the metavariable context: what `isDefEq` cached there was
found later where Lean computes it again, so `grind` took fewer fresh names than the reference,
and ISTA-PLV/Coinductive's `ITree/InterpM.lean` wrote a different `.olean.private`. This file
counts the fresh names of `grind` calls: under `diagnostics`, where slean's engine finds a term
in a cache only if Lean does (spec 027 FR43), and so takes its names (without, it may take fewer:
DIFFERENCES.md).
-/

open Lean Elab Tactic in
elab "count_grind " t:tactic : tactic => do
  let i0 := (← getNGen).idx
  evalTactic t
  let i1 := (← getNGen).idx
  logInfo m!"fresh names: {i1 - i0}"

@[reducible] def otherMonad : Monad Option := { instMonadOption with }
theorem bind_some' {α : Type u} (x : Option α) : (x >>= some) = x := by cases x <;> rfl

set_option diagnostics true
set_option diagnostics.threshold 1000000

example (x : Option Nat) : @bind Option otherMonad.toBind _ _ x some = x := by
  count_grind grind [bind_some']

-- The theorem's instance at two universes.
example (x : Option Nat) (y : Option (Type 2)) :
    @bind Option otherMonad.toBind _ _ x some = x ∧ (y >>= some) = y := by
  count_grind grind [bind_some']

example (x : Option Nat) (h : (x >>= some) = none) : x = none := by
  count_grind grind [bind_some']
