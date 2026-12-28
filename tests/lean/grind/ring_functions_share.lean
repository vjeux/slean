import Lean
/-!
spec 027 FR82: a program calls Lean's functions on `grind`'s ring polynomials by name. `grind`'s own solver has these in blocks, but a call doesn't go there and back: it takes the steps
that Lean's function takes, whatever is behind the place where that stops, and gives back the argument's own objects where Lean's does. So a loop over a polynomial of 1,000 terms takes a
hundred times what one of 10 does, and not ten thousand times. (While each call made a block of its argument and a chain of the result, 8,000 calls of `insert` on 8,000 terms took
5.5 s, where official Lean takes 2.4 ms.)
-/
open Lean Grind.CommRing

unsafe def isSameImpl {α : Type} (a b : α) : Bool := ptrAddrUnsafe a == ptrAddrUnsafe b
/-- Whether `a` and `b` are one object. -/
@[implemented_by isSameImpl] opaque isSame {α : Type} (a b : α) : Bool

/-- `n` terms, each greater than the ones behind it. -/
def terms (n : Nat) : Poly := n.fold (init := .num 1) fun i _ p => .add (Int.ofNat i + 2) (.mult ⟨0, i + 1⟩ .unit) p
/-- `n` powers. -/
def powers (n : Nat) : Mon := n.fold (init := .unit) fun i _ m => .mult ⟨n - i, 1⟩ m
def tail : Poly → Poly | .num k => .num k | .add _ _ p => p
def tailM : Mon → Mon | .unit => .unit | .mult _ m => m

/-- What `f` takes in heartbeats. -/
@[noinline] def took {α : Type} (f : Unit → α) (use : α → Bool) : IO Nat := do
  let mut least := none
  for _ in [0:2] do
    let before ← IO.getNumHeartbeats
    let r := f ()
    let after ← IO.getNumHeartbeats
    if use r then IO.println "(so that the result is made)"
    least := some (min (after - before) (least.getD (after - before)))
  return least.getD 0

run_meta do
  for n in [10, 100, 1000] do
    let p := terms n
    let m := powers n
    let large : Mon := .mult ⟨0, 2000⟩ .unit
    let onP := fun (q : Poly) => q.length == 123456789
    let onM := fun (q : Mon) => q.length == 123456789
    let mut out := #[]
    for (what, f) in [("insert in front", fun (_ : Unit) => p.insert 5 large), ("addConst 0", fun _ => p.addConst 0), ("mulConst 1", fun _ => p.mulConst 1),
        ("combine with 0", fun _ => p.combine (.num 0)), ("insert of 0", fun _ => p.insert 0 large)] do
      out := out.push s!"{what}: {← took f onP}, {isSame p (f ())} {isSame p (tail (f ()))}"
    out := out.push s!"mulPow in front: {← took (fun _ => m.mulPow ⟨0, 1⟩) onM}, {isSame m (tailM (m.mulPow ⟨0, 1⟩))}"
    out := out.push s!"mul by unit: {← took (fun _ => m.mul .unit) onM}, {isSame m (m.mul .unit)}"
    out := out.push s!"degree {← took (fun _ => p.degree) (· == 123456789)}, lc {← took (fun _ => p.lc) (· == 123456789)}, lm {← took (fun _ => p.lm) onM}"
    out := out.push s!"divides {← took (fun _ => p.divides large) fun _ => false}, isZero {← took (fun _ => p.isZero) fun _ => false}"
    logInfo m!"{n}: {out}"
