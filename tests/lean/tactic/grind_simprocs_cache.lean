import Lean
/-!
`Grind.getSimprocs` (the set grind's normalizer uses: the `seval` simprocs and grind's own) after the
`seval` set changes: a simproc added to it, then erased, must show in the next result. slean keeps
the last result while the `seval` set is the same object.
-/

-- spec 001 FR1: slean's output is Lean v4.36.0's.

open Lean Meta Simp

def myF (n : Nat) : Nat := n + 0

def hasMyF : MetaM Bool := do
  let s ← Lean.Meta.Grind.getSimprocs
  return s[0]!.simprocNames.contains `reduceMyF

#eval show MetaM Unit from do IO.println s!"before: {← hasMyF}"

simproc [seval] reduceMyF (myF _) := fun e => do
  let_expr myF n ← e | return .continue
  return .done { expr := n }

#eval show MetaM Unit from do IO.println s!"after adding: {← hasMyF}"

attribute [-seval] reduceMyF

#eval show MetaM Unit from do IO.println s!"after erasing: {← hasMyF}"

-- grind's own simprocs are in every result
#eval show MetaM Unit from do
  let s ← Lean.Meta.Grind.getSimprocs
  IO.println s!"simpEq: {s[0]!.simprocNames.contains ``Lean.Meta.Grind.simpEq}, reduceCtorEq erased: {s[0]!.erased.contains ``reduceCtorEq}"

example (a b : Nat) (h : a = b) (h' : b = 3) : a + 0 = 3 := by grind
