import Lean
open Lean

/-!
`Core.instantiateValueLevelParams` on a constant without a value throws Lean's error from Rust
(spec 021 FR22), and on a definition returns its value.
-/

#eval show CoreM Unit from do
  let c ← getConstInfo ``Nat
  discard <| Core.instantiateValueLevelParams c []

#eval show CoreM Unit from do
  let c ← getConstInfo ``Nat.add
  IO.println (← Core.instantiateValueLevelParams c []).isLambda
