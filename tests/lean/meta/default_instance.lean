import Lean
open Lean Meta

/-! addDefaultInstance against Lean: a class instance registered as a default (seen by the
extension and by elaboration), a non-class head and an unknown constant rejected. -/

class MyDefault (α : Type) where
  val : α

instance instMyDefaultNat : MyDefault Nat := ⟨42⟩
def notAnInstance : Nat := 0

#eval show MetaM Unit from do
  addDefaultInstance ``instMyDefaultNat 100
  let insts := (defaultInstanceExtension.getState (← getEnv)).defaultInstances.find? ``MyDefault
  IO.println s!"{insts}"
  try addDefaultInstance ``notAnInstance catch e => IO.println s!"error: {← e.toMessageData.toString}"
  try addDefaultInstance `nonexistent catch e => IO.println s!"error: {← e.toMessageData.toString}"

attribute [default_instance] instMyDefaultNat
