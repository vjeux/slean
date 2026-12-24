import Lean
/-!
`evalConst` of a function `g` beside the file's own `g._boxed` (spec 015 FR10): Lean's interpreter runs the one that has the
name of `g`'s boxed version, and so does slean once `g` was compiled just in time. (The compiler makes none for this `g`,
which takes and returns objects that it owns.)
-/
open Lean

@[noinline] def g (x : List Nat) : List Nat := 1 :: x
@[noinline] def g._boxed (x : List Nat) : List Nat := 2 :: x
def often : Nat → List Nat → List Nat
  | 0, x => x
  | k + 1, x => often k ((g x).take 1)

unsafe def askUnsafe : CoreM (List (List Nat)) := do
  let mut r := []
  for n in [0, 1, 5000, 5000] do
    r := often n [] :: r
    let f ← evalConst (List Nat → List Nat) `g
    r := f [] :: r
  return r
@[implemented_by askUnsafe] opaque ask : CoreM (List (List Nat))
#eval ask
#eval ask
