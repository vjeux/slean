-- Lean source
import Lean
open Lean

unsafe def save : IO Unit := do
  let _ ← CompactedRegion.save "NatAdd.olean" `NatAdd `Nat.add #[] none

@[implemented_by save] opaque saveSafe : IO Unit
def main : IO Unit := saveSafe
