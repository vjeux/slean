-- lsp-edits: module DocsBehind
-- spec 043 FR3: as many documentations behind the environment that came back as there were before it, and others.
import Lean
open Lean Elab Command Meta
initialize saved : IO.Ref (Option Environment) ← IO.mkRef none
elab "save_env" : command => do saved.set (some (← getEnv))
elab "restore_env" : command => do if let some e ← saved.get then setEnv e
elab "docs" : command => do logInfo m!"{(getMainModuleDoc (← getEnv)).toArray.map fun d => (d.declarationRange.pos.line, d.doc)}"
-- lsp-edits: first version
import DocsBehind
/-! zero -/
save_env
/-! one -/
theorem edited : 1 = 1 := by rfl
theorem one : 1 = 1 := rfl
restore_env
/-! other -/
theorem one : 2 = 2 := rfl
docs
/-! third -/
theorem two : 2 = 2 := rfl
docs
-- lsp-edits: next version
import DocsBehind
/-! zero -/
save_env
/-! one -/

theorem edited : 1 = 1 := by rfl
theorem one : 1 = 1 := rfl
restore_env
/-! other -/
theorem one : 2 = 2 := rfl
docs
/-! third -/
theorem two : 2 = 2 := rfl
docs
-- lsp-edits: next version
import DocsBehind
/-! zero -/
save_env
/-! one -/

theorem edited : 1 = 1 := by rfl
theorem one : 1 = 1 := rfl
restore_env
/-! other -/
theorem one : 2 = 2 := rfl
docs
/-! third -/
theorem two : 2 = 2 := rfl
docs
theorem three : 3 = 3 := rfl
docs
-- lsp-edits: next version
import DocsBehind
/-! zero -/
save_env
/-! one -/
theorem edited : 1 = 1 := by rfl
theorem one : 1 = 1 := rfl
restore_env
/-! other -/
theorem one : 2 = 2 := rfl
docs
/-! third -/
theorem two : 2 = 2 := rfl
docs
theorem three : 3 = 3 := rfl
docs
