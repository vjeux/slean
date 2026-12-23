import Lean
/-!
`evalConst` of a function `g` beside the file's own `g._boxed` (spec 015 FR10): Lean's interpreter runs the one that has the
name of `g`'s boxed version, and so does slean once `g` was compiled just in time. So it is for a function over numbers, whose
own `s._boxed` takes the objects that it's passed as they are.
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

@[noinline] def s (n : UInt8) : UInt8 := n + 1
@[noinline] def s._boxed (n : UInt8) : UInt8 := n + 2
def oftenS : Nat → UInt8 → UInt8
  | 0, x => x
  | k + 1, x => oftenS k (s x)

unsafe def askSUnsafe : CoreM (List (List UInt8)) := do
  let mut r := []
  for n in [0, 1, 5000, 5000] do
    r := [oftenS n 0] :: r
    let f ← evalConst (UInt8 → UInt8) `s
    r := (List.replicate 2 3).map f :: r
    r := ((List.replicate (n + 1) 3).map s).take 2 :: r
  return r
@[implemented_by askSUnsafe] opaque askS : CoreM (List (List UInt8))
#eval askS
#eval askS
