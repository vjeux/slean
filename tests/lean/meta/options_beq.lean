import Lean
open Lean

/-! `BEq Options` (Options.lean:41, `o₁.map.beq o₂.map`), against Lean: empty options, the same
entries inserted in different orders, a differing value, a differing key, different sizes, and
values of different constructors. -/

#eval show CoreM Unit from do
  let e : Options := {}
  let a := (e.set `x (1 : Nat)).set `y true
  let b := (e.set `y true).set `x (1 : Nat)
  let c := (e.set `y true).set `x (2 : Nat)
  let d := (e.set `y true).set `z (1 : Nat)
  let f := e.set `y true
  let g := (e.set `y "true").set `x (1 : Nat)
  IO.println [e == e, a == b, a == c, a == d, a == f, f == a, a == g, e == f]
