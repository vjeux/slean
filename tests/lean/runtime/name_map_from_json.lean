import Lean

/-!
spec 002 FR7: `NameMap.fromJson?` ends at the first key or value that cannot be read, with its
error, whatever comes after it.
-/

open Lean

def nameMap (s : String) : Except String (List (Name × Nat)) := do
  return (← fromJson? (α := NameMap Nat) (← Json.parse s)).toList

#eval nameMap "{\"a\": 1, \"b\": 2}"
#eval nameMap "{\"a\": null, \"b\": 1}"
#eval nameMap "{\"a\": 1, \"b\": null}"
#eval nameMap "{\"a\": 1, \"..\": 1, \"b\": 2}"
#eval nameMap "{\"..\": 1, \"b\": null, \"[anonymous]\": 2}"
