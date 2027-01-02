-- lsp-edits: module LinterEnds
-- spec 043 FR39: a linter of a command below ends what a proof further up waits for: that of `end`, which has no proof of its own and waits for none. A build that keeps its commands, or is given them, has the
-- linters that use a cell run one after the other, each behind the proofs of its command: so this one would wait for that proof, and the proof for it.
-- (The linter takes what's in the cell out of it, since an editor's process keeps the cell from one version to the next: what it finds is what this version's proof has put there. And each edit has the proof wait anew.)
import Lean
open Lean Elab Command
/-- What the proof `waits` waits for, and a linter of a command below keeps. -/
initialize kept : IO.Ref (Option (IO.Promise Nat)) ← IO.mkRef none
elab "waits_for_it" : tactic => do
  let p ← IO.Promise.new
  kept.set (some p)
  let n := p.result?.get
  logInfo m!"it's {n}"
initialize addLinter {
  run := fun stx => do
    if (stx.find? (·.isOfKind ``Parser.Command.end)).isSome then
      let its := kept.modifyGet ((·, none))
      let mut p ← its
      while p.isNone do IO.sleep 5; p ← its
      if let some q := p then q.resolve 7
  name := `keeps_it }
-- lsp-edits: first version
import LinterEnds
theorem above : 1 = 1 := rfl
section
theorem waits : 1 = 1 := by waits_for_it; rfl
end
theorem below : 2 = 2 := rfl
theorem last : 3 = 3 := rfl
-- lsp-edits: next version
import LinterEnds
theorem above : 1 = 1 := by rfl
section
theorem waits : 1 = 1 := by waits_for_it; rfl
end
theorem below : 2 = 2 := rfl
theorem last : 3 = 3 := rfl
-- lsp-edits: next version
import LinterEnds
theorem above : 1 = 1 := by rfl
section
theorem waits : 1 = 1 := by skip; waits_for_it; rfl
end
theorem below : 2 = 2 := rfl
theorem last : 3 = 3 := rfl
