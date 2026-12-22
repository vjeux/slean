import Lean

/-!
spec 027 FR20: a structural recursion's smart-unfolding body (`_sunfold`) decoded for the
native `isDefEq` keeps its metadata maps in the question's table, so that an assignment holding
one is written back as Meta's: `show Nat.succ _ = _` unifies `Nat.succ ?m` with `g 0`, which
unfolds to `Nat.succ` of a term under a metadata map (here a term elaborator's), and assigns
`?m` that term. The output is reference Lean's.
-/

open Lean Elab Term in
elab "mark% " t:term : term <= ty => do
  let e ← elabTerm t ty
  return mkMData (KVMap.empty.insert `myKey (.ofNat 1)) e

def g : Nat → Nat
  | 0 => Nat.succ (mark% 5)
  | n+1 => g n

example : g 0 = Nat.succ 5 := by
  show Nat.succ _ = _
  rfl

example (n : Nat) : g (n + 1) = g n := by
  show g n = _
  rfl

#check (rfl : g 0 = Nat.succ 5)
