import Lean

/-!
`deriving TypeName` (Lean/Elab/Deriving/TypeName.lean's handler): the `instImpl`/`inst`/`instance`
commands it elaborates per declaration, for a structure, an inductive type, a name that needs
escaping and a namespaced name, and its error for universe level parameters (spec 001 FR1/FR3).
-/

open Lean

structure Foo where
  x : Nat
  deriving TypeName

inductive Bar where
  | a | b
  deriving TypeName

namespace Outer
structure Inner where
  y : Bool
  deriving TypeName
end Outer

structure «weird name» where
  z : Nat

deriving instance TypeName for «weird name»

/-- info: `Foo -/
#guard_msgs in
#eval TypeName.typeName Foo

/-- info: `Bar -/
#guard_msgs in
#eval TypeName.typeName Bar

/-- info: `Outer.Inner -/
#guard_msgs in
#eval TypeName.typeName Outer.Inner

/-- info: `«weird name» -/
#guard_msgs in
#eval TypeName.typeName «weird name»

/-- info: some 3 -/
#guard_msgs in
#eval ((Dynamic.mk (Foo.mk 3)).get? Foo).map (·.x)

structure Baz.{u} (α : Type u) where
  x : α

/-- error: Baz has universe level parameters -/
#guard_msgs in
deriving instance TypeName for Baz
