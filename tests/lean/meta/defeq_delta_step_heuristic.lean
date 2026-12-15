import Lean
open Lean Elab Command

/-!
spec 001 FR3, spec 004 FR9: `isDefEqDeltaStep`'s `if t.isApp && s.isApp && (← tryHeuristic t s)`
runs `tryHeuristic` before it tests the condition (do-notation hoists nested actions to the
enclosing statement), so on two constants `I.{v} =?= I.{?u}` under a projection it still unifies
the universe levels first. A port that short-circuited the condition skipped it, unfolded both
sides instead, and allocated a different number of fresh names: a Mathlib module's
.olean.private recorded a different `_uniq` index.
-/

universe u v

structure Bundle where
  carrier : Type u

def I : Bundle.{u} := ⟨ULift.{u} Nat⟩

def f (x : I.{u}.carrier) : I.{u}.carrier := x

set_option pp.all true in
set_option trace.Meta.isDefEq true in
set_option trace.Meta.isDefEq.delta true in
example (x : I.{v}.carrier) : I.{v}.carrier := f x

run_cmd do
  let id ← liftCoreM mkFreshId
  logInfo m!"next fresh name: {id}"
