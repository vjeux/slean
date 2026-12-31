-- spec 043 FR30: a scope (`Scope`) has the shape of a command's context, and its list of what's open is where the context has the byte that the command begins at. Whoever reads that list
-- learns of no place in the file, also where nothing is open and the list is as empty as the byte 0. (Mathlib's `to_additive` and `to_dual` read it, for each command that they're given
-- attributes with.) So nothing is opened here for the whole file.
import Lean

def whatIsOpen : Lean.Elab.Command.CommandElabM Nat := do
  return (← Lean.Elab.Command.getScope).openDecls.length
elab "what_is_open" : command => do discard whatIsOpen
-- reads: no place
what_is_open
-- reads: no place
open Lean in
what_is_open

-- (a command's context)
def beginsAt : Lean.Elab.Command.CommandElabM Nat := do
  return (← read).cmdPos.byteIdx
elab "begins_at" : command => do discard beginsAt
-- reads: a byte
begins_at
