import Lean
/-!
Spec 001 FR1: `ConstantFold.registerFolder`, `getFolder` and `natPowThreshold` (elab-decl batch
29): a folder registered for a constant and found by `getFolders`, the error for a declaration
that is not a `Folder` and for a missing one, with output compared to the reference Lean's.
-/
open Lean Compiler LCNF Simp ConstantFold

def myFolder : Folder := fun _ => return none
def notAFolder : Nat := 3

#eval natPowThreshold

#eval show CoreM Unit from do
  registerFolder ``Nat.gcd ``myFolder
  let folders ← getFolders
  IO.println s!"{(folders.find? ``Nat.gcd).isSome} {(folders.find? ``Nat.add).isSome} \
    {(folders.find? ``Nat.lcm).isSome}"

#eval show CoreM Unit from do
  try registerFolder ``Nat.lcm ``notAFolder
  catch e => IO.println s!"error: {← e.toMessageData.toString}"
  let folders ← getFolders
  IO.println s!"{(folders.find? ``Nat.lcm).isSome}"

#eval show CoreM Unit from do
  try registerFolder ``Nat.lcm `noSuchFolder
  catch e => IO.println s!"error: {← e.toMessageData.toString}"
