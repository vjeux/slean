import Lean
/-!
spec 002 FR17: derived closures and defaults whose IR runs the reset/reuse expansion (a join
point, `isShared`, the exclusive cell's `setTag`/`set`): the default `AttributeImpl`'s `erase`
(`throwError m!"Attribute `[{name}]` cannot be erased"` in AttrM, its `EST.Out` cell reused for
the error) and `PersistentArray`'s `Inhabited` default.
-/
open Lean

#eval show CoreM Unit from do
  try
    (default : AttributeImpl).erase `foo
    IO.println "no error"
  catch e => IO.println (← e.toMessageData.toString)

#eval show CoreM Unit from do
  let impl : AttributeImpl := { (default : AttributeImpl) with name := `myAttr }
  try impl.erase `bar catch e => IO.println (← e.toMessageData.toString)

#eval ((default : PersistentArray Nat).push 3 |>.push 4).toArray
#eval (default : PersistentArray String).size
