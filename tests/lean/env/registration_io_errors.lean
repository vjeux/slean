import Lean
open Lean

/-!
Registration errors raised in Rust (spec 017 FR17): a repeated internal exception id, and a
reserved-name predicate registered after initialization.
-/

#eval show IO Unit from do
  try discard <| registerInternalExceptionId `postpone
  catch e => IO.println e

#eval show IO Unit from do
  try registerReservedNamePredicate (fun _ => true) fun _ _ => false
  catch e => IO.println e
