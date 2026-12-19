import Lean
open Lean

/-! `Lean.Parser.withCache`'s builtin doc string (Parser/Types.lean, `@[builtin_doc]`), whose
registration is now a Rust init step, against Lean. -/

#eval show CoreM Unit from do
  match ← findDocString? (← getEnv) ``Lean.Parser.withCache with
  | some d => IO.println d
  | none => IO.println "(none)"
