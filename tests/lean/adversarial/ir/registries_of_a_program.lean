import Lean.Attributes
/-!
What Lean's registries hold as a program starts (spec 035 FR33): what all of `Lean` registers there, the modules
that the program doesn't import too. This program needs nothing of `Lean` that slean's `libleanshared` doesn't
have, so there's no shim beside it. From Dec 20 to Dec 23, 2026 such a program saw what its imports had
registered: this one said 22 attributes and 44 extensions, where stock Lean says 187 and 197.
-/
open Lean

def registered : IO (Nat × Nat) := do
  return ((← attributeMapRef.get).size, (← persistentEnvExtensionsRef.get).size)

initialize
  let (attributes, extensions) ← registered
  IO.println s!"starting: {attributes} attributes, {extensions} extensions"

def main : IO Unit := do
  let (attributes, extensions) ← registered
  IO.println s!"{attributes} attributes, {extensions} extensions"

#eval main
