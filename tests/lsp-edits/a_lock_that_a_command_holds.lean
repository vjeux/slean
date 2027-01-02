-- lsp-edits: module HoldsALock
-- spec 043 FR39: a command takes a lock of an initializer's and holds it on; the linter of one further down asks whether it's free, and says so. That's a question to the lock, and a build that gives commands back goes by what it finds there, as one from nothing does.
import Lean
import Std.Sync.Mutex
open Lean Elab Command
initialize lock_ : Std.BaseMutex ← Std.BaseMutex.new
elab "takes_it" : command => do discard lock_.tryLock
initialize addLinter {
  run := fun stx => do
    if (stx.find? (·.getId == `asks)).isSome then
      let free ← lock_.tryLock
      if free then lock_.unlock
      logInfoAt stx m!"free: {free}"
  name := `asks_whether_its_free }
-- lsp-edits: first version
import HoldsALock
-- lsp-edits: after the same edits
theorem first : 1 = 1 := rfl
theorem a : 1 = 1 := rfl
theorem asks : 1 = 1 := rfl
theorem c : 1 = 1 := rfl
-- lsp-edits: next version
import HoldsALock
-- lsp-edits: after the same edits
theorem first : 2 = 2 := rfl
theorem a : 1 = 1 := rfl
theorem asks : 1 = 1 := rfl
theorem c : 1 = 1 := rfl
-- lsp-edits: next version
import HoldsALock
-- lsp-edits: after the same edits
takes_it
theorem a : 1 = 1 := rfl
theorem asks : 1 = 1 := rfl
theorem c : 1 = 1 := rfl
-- lsp-edits: next version
import HoldsALock
-- lsp-edits: after the same edits
takes_it
theorem a : 1 = 1 := rfl
theorem more : 1 = 1 := rfl
theorem asks : 1 = 1 := rfl
theorem c : 1 = 1 := rfl
-- lsp-edits: next version
import HoldsALock
-- lsp-edits: after the same edits
theorem first : 1 = 1 := rfl
theorem a : 1 = 1 := rfl
theorem asks : 1 = 1 := rfl
theorem c : 1 = 1 := rfl
