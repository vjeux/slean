-- lsp-edits: module ComesBack
-- spec 043 FR3: an environment from above the edit comes back below it, and the edit moves lines and nothing else. What was dropped by that stays gone: a constant, where it stands, and the documentation.
import Lean
open Lean Elab Command Meta
initialize saved : IO.Ref (Option Environment) ← IO.mkRef none
elab "save_env" : command => do saved.set (some (← getEnv))
elab "restore_env" : command => do if let some e ← saved.get then setEnv e
elab "ranges" : command => do
  let env ← getEnv
  let mut all := #[]
  for (n, _) in env.constants.map₂.toList do
    if let some r := declRangeExt.find? (level := .server) env n then all := all.push s!"{n} {r.range.pos.line}:{r.range.pos.column}"
  logInfo m!"{all.qsort (· < ·)}"
elab "docs" : command => do logInfo m!"{(getMainModuleDoc (← getEnv)).toArray.map fun d => (d.declarationRange.pos.line, d.doc)}"
elab "knows " n:ident : command => do logInfo m!"{((← getEnv).find? n.getId).isSome} {(declRangeExt.find? (level := .server) (← getEnv) n.getId).isSome}"
-- lsp-edits: first version
import ComesBack
/-! zero -/
theorem zero : 0 = 0 := rfl
save_env
/-! one -/
theorem edited : 1 = 1 := by rfl
theorem one : 1 = 1 := rfl
/-! two -/
restore_env
theorem one : 2 = 2 := rfl
theorem two : 2 = 2 := rfl
docs
knows edited
ranges
-- lsp-edits: next version
import ComesBack
/-! zero -/
theorem zero : 0 = 0 := rfl
save_env
/-! one -/

theorem edited : 1 = 1 := by rfl
theorem one : 1 = 1 := rfl
/-! two -/
restore_env
theorem one : 2 = 2 := rfl
theorem two : 2 = 2 := rfl
docs
knows edited
ranges
-- lsp-edits: next version
import ComesBack
/-! zero -/
theorem zero : 0 = 0 := rfl
save_env
/-! one -/


theorem edited : 1 = 1 := by rfl
theorem one : 1 = 1 := rfl
/-! two -/
restore_env
theorem one : 2 = 2 := rfl
theorem two : 2 = 2 := rfl
docs
knows edited
ranges
-- lsp-edits: next version
import ComesBack
/-! zero -/
theorem zero : 0 = 0 := rfl
save_env
/-! one -/
theorem edited : 1 = 1 := by rfl
theorem one : 1 = 1 := rfl
/-! two -/
restore_env
theorem one : 2 = 2 := rfl
theorem two : 2 = 2 := rfl
docs
knows edited
ranges
