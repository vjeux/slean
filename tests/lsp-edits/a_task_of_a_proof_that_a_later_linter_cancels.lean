-- lsp-edits: module ProofsTaskIsCanceled
-- spec 043 FR39: a proof waits for a task of its own, which goes on until it's canceled: by a linter of a command below it.
import Lean
open Lean Elab Command
initialize kept : IO.Ref (Option (Task (Except IO.Error Unit))) ← IO.mkRef none
elab "waits_for_its_end" : tactic => do
  let t ← IO.asTask do while !(← IO.checkCanceled) do IO.sleep 5
  kept.set (some t)
  discard <| IO.ofExcept t.get
  logInfo m!"it ended"
initialize addLinter {
  run := fun stx => do
    if (stx.find? (·.isOfKind ``Parser.Command.end)).isSome then
      let mut p ← kept.get
      while p.isNone do IO.sleep 5; p ← kept.get
      if let some t := p then IO.cancel t
  name := `ends_it }
-- lsp-edits: first version
import ProofsTaskIsCanceled
theorem above : 1 = 1 := rfl
section
theorem waits : 1 = 1 := by waits_for_its_end; rfl
end
theorem below : 2 = 2 := rfl
theorem last : 3 = 3 := rfl
-- lsp-edits: next version
import ProofsTaskIsCanceled
theorem above : 1 = 1 := by rfl
section
theorem waits : 1 = 1 := by waits_for_its_end; rfl
end
theorem below : 2 = 2 := rfl
theorem last : 3 = 3 := rfl
-- lsp-edits: next version
import ProofsTaskIsCanceled
theorem above : 1 = 1 := by rfl
section
theorem waits : 1 = 1 := by waits_for_its_end; exact rfl
end
theorem below : 2 = 2 := rfl
theorem last : 3 = 3 := rfl
