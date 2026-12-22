import Lean
open Lean

/-!
`Attribute.add`/`Attribute.erase` on an attribute the environment does not know: the error thrown
in Rust (spec 017 FR12).
-/

def foo := 1

#eval show CoreM Unit from do
  try Attribute.add ``foo `noSuchAttr .missing .global
  catch e => IO.println s!"add: {← e.toMessageData.toString}"
  try Attribute.erase ``foo `noSuchAttr
  catch e => IO.println s!"erase: {← e.toMessageData.toString}"

attribute [noSuchAttr] foo
