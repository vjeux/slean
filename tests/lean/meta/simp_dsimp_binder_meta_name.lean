import Lean
/-!
spec 027 FR27: a variable the native `dsimp` opens for a binder (`Meta.transform`'s
`lambdaTelescope`) takes the name Meta's `mkFreshFVarId` gives it, noted for the terms the
engine hands to Lean and for `Expr.lt`'s order of atoms: a dsimproc the engine does not implement,
handed the term under `fun m`, sees `m` named by Meta's generator (`_uniq`), not by one of the
engine's own.
-/
open Lean Meta Simp

dsimproc showFVar (Nat.succ _) := fun e => do
  if let .fvar id := e.appArg! then
    logInfo m!"{mkFVar id} is named by {id.name.getPrefix}"
  return .continue

example (P : (Nat → Nat) → Prop) (h : P fun m => Nat.succ m) : P fun m => Nat.succ m + 0 := by
  dsimp only [showFVar, Nat.add_zero]
  exact h
