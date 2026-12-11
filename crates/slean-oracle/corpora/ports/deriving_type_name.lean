import Lean.Elab.Deriving.TypeName
/-!
Exercises `Lean.Elab.Deriving.TypeName` (slean-deriving's port): `deriving TypeName` for
types without universe parameters (the quotation's commands, an escaped name), and the
handler's error for a type with universe parameters.
-/
open Lean

structure Point where
  x : Nat
  y : Nat
  deriving TypeName

#eval TypeName.typeName Point

inductive «weird name» where
  | a
  deriving TypeName

#eval TypeName.typeName «weird name»

namespace Deep.Nested
inductive Color where
  | red | green
  deriving TypeName
end Deep.Nested

#eval TypeName.typeName Deep.Nested.Color

structure Box (α : Type u) where
  val : α
  deriving TypeName
