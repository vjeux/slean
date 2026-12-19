module

meta import Lean

/-!
spec 002 FR16: Lean.Compiler.LCNF.PhaseExt's transparency sets in a module (where they apply):
`isDeclTransparent` before and after `setDeclTransparent`, per phase, and a second
`setDeclTransparent` that returns the environment itself.
-/

open Lean Compiler LCNF

#eval show CoreM Unit from do
  let env ← getEnv
  IO.println s!"module: {env.header.isModule}"
  IO.println s!"before: {isDeclTransparent env .base `foo} {isDeclTransparent env .mono `foo}"
  let env := setDeclTransparent env .base `foo
  IO.println s!"after base: {isDeclTransparent env .base `foo} {isDeclTransparent env .mono `foo} {isDeclTransparent env .impure `foo}"
  let env2 := setDeclTransparent env .base `foo
  IO.println s!"again: {unsafe ptrAddrUnsafe env2 == ptrAddrUnsafe env}"
