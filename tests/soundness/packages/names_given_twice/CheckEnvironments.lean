import Lean
open Lean
/-! The function `go` of two environments, one importing `NamedOne` and one `NamedTwo`, called in turn. -/
unsafe def goOf (m : Name) : IO (Nat → Nat) := do
  IO.ofExcept ((← importModules #[{ module := m }] {}).evalConst (Nat → Nat) {} `go)

unsafe def called : IO (List Nat) := do
  initSearchPath (← findSysroot)
  let one ← goOf `NamedOne
  let two ← goOf `NamedTwo
  return [one 300000, two 300000, one 300000, two 300000, one 7, two 7, one 3, two 3]

#eval show IO Unit from do
  let l ← called
  unless l = [49049, 198104, 49049, 198104, 14, 21, 9, 15] do throw (.userError s!"{l}")
