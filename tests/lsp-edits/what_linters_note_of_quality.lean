-- lsp-edits: module Quality
-- spec 043 FR39: linters note something of code quality, which goes into the module's file at its end, whichever commands were given back. Lean 4.35.0 hands what the commands above have noted on
-- from state to state, where a program can count it, or take it away. (From 4.36.0 on a command begins with none.)
import Lean
open Lean Elab Command
def noted (n : Nat) : Linter.CodeQualityLogEntry := { linter? := none, entry := { name := "noted", source := .module `m, value := .scalar n.toFloat } }
initialize addLinter {
  name := `notes
  run := fun stx => do if (stx.find? fun s => s.isIdent && Name.isPrefixOf `noted s.getId).isSome then modifyEnv (Linter.codeQualityLogExt.addEntry · (noted 1)) }
elab "counts_them " x:ident : command => do
  let n := (← get).codeQualityEntryTasks.foldl (fun n t => n + t.get.size) 0
  elabCommand (← `(theorem $x : $(quote n) = $(quote n) := rfl))
elab "notes_one" : command => modify fun s => { s with codeQualityEntryTasks := s.codeQualityEntryTasks.push (.pure #[noted 2]) }
elab "takes_them_away" : command => modify fun s => { s with codeQualityEntryTasks := #[] }
-- lsp-edits: first version
import Quality
theorem edited : 1 + 1 = 2 := rfl
theorem noted.first : 1 + 1 = 2 := rfl
theorem between : 1 + 1 = 2 := rfl
counts_them one
notes_one
theorem noted.too : 1 + 1 = 2 := rfl
counts_them two
theorem nothing : 1 + 1 = 2 := rfl
theorem between_too : 1 + 1 = 2 := rfl
theorem noted.last : 1 + 1 = 2 := rfl
counts_them three
#check one
#check two
#check three
-- lsp-edits: next version
import Quality
theorem edited : 1 + 1 = 2 := by decide
theorem noted.first : 1 + 1 = 2 := rfl
theorem between : 1 + 1 = 2 := rfl
counts_them one
notes_one
theorem noted.too : 1 + 1 = 2 := rfl
counts_them two
theorem nothing : 1 + 1 = 2 := rfl
theorem between_too : 1 + 1 = 2 := rfl
theorem noted.last : 1 + 1 = 2 := rfl
counts_them three
#check one
#check two
#check three
-- lsp-edits: next version
import Quality
theorem edited : 1 + 1 = 2 := by decide
theorem first : 1 + 1 = 2 := rfl
theorem between : 1 + 1 = 2 := rfl
counts_them one
notes_one
theorem noted.too : 1 + 1 = 2 := rfl
counts_them two
theorem nothing : 1 + 1 = 2 := rfl
theorem between_too : 1 + 1 = 2 := rfl
theorem noted.last : 1 + 1 = 2 := rfl
counts_them three
#check one
#check two
#check three
-- lsp-edits: next version
import Quality
theorem edited : 1 + 1 = 2 := rfl
theorem first : 1 + 1 = 2 := rfl
theorem between : 1 + 1 = 2 := rfl
counts_them one
notes_one
theorem noted.too : 1 + 1 = 2 := rfl
counts_them two
takes_them_away
theorem between_too : 1 + 1 = 2 := rfl
theorem noted.last : 1 + 1 = 2 := rfl
counts_them three
#check one
#check two
#check three
-- lsp-edits: next version
import Quality
theorem edited : 1 + 1 = 2 := by decide
theorem noted.first : 1 + 1 = 2 := rfl
theorem between : 1 + 1 = 2 := rfl
counts_them one
notes_one
theorem noted.too : 1 + 1 = 2 := rfl
counts_them two
takes_them_away
theorem between_too : 1 + 1 = 2 := rfl
theorem noted.last : 1 + 1 = 2 := by decide
counts_them three
#check one
#check two
#check three
-- lsp-edits: next version
import Quality
theorem edited : 1 + 1 = 2 := by decide
theorem noted.first : 1 + 1 = 2 := rfl
theorem between : 1 + 1 = 2 := rfl
counts_them one
theorem nothing_either : 1 + 1 = 2 := rfl
theorem noted.too : 1 + 1 = 2 := rfl
counts_them two
theorem nothing : 1 + 1 = 2 := rfl
theorem between_too : 1 + 1 = 2 := rfl
theorem noted.last : 1 + 1 = 2 := by decide
counts_them three
#check one
#check two
#check three
-- lsp-edits: next version
import Quality
theorem edited : 1 + 1 = 2 := rfl
theorem noted.first : 1 + 1 = 2 := rfl
theorem between : 1 + 1 = 2 := rfl
counts_them one
notes_one
theorem noted.too : 1 + 1 = 2 := rfl
counts_them two
theorem nothing : 1 + 1 = 2 := rfl
theorem between_too : 1 + 1 = 2 := rfl
theorem noted.last : 1 + 1 = 2 := rfl
counts_them three
#check one
#check two
#check three
