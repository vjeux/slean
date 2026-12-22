import Lean
import P.Low
open Lean Elab Command
initialize marks : IO.Ref (List String) ← IO.mkRef ["start"]
@[noinline] def mark (s : String) : IO (List String) := do marks.modify (s :: ·); marks.get
syntax (name := marked) "#marked" : command
/-- Lean calls it from the module's own shared library, where it was registered. -/
@[builtin_command_elab marked] def elabMarked : CommandElab := fun _ => do logInfo m!"{← mark "command"} {← down 1}"
