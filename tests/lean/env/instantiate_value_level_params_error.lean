import Lean
open Lean

/-!
`Core.instantiateValueLevelParams` on a constant without a value throws Lean's error from Rust
(spec 023 FR32), and on a definition returns its value.
-/

#eval show CoreM Unit from do
  let c ← getConstInfo ``Nat
  discard <| Core.instantiateValueLevelParams c []

#eval show CoreM Unit from do
  let c ← getConstInfo ``Nat.add
  IO.println (← Core.instantiateValueLevelParams c []).isLambda
