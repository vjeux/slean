import Lean
open Lean

/-! Lean.Shell's option registrations (Shell.lean:184-191), now Rust init steps, against Lean:
`max_memory`, `timeout` and `verbose` with the runtime's defaults and their private declaring
names. -/

#eval show IO Unit from do
  let decls ← getOptionDecls
  for n in [`max_memory, `timeout, `verbose] do
    match decls.find? n with
    | some d => IO.println s!"{n}: {repr d.defValue} [{d.declName}] '{d.descr}'"
    | none => IO.println s!"{n}: (none)"
