-- lsp-edits: module SetsNames
-- spec 031 FR99: a program's command gives the generators of names another prefix and another parent. The commands below make theirs of that, and one says what they are.
import Lean
open Lean Elab Command
elab "sets_names " n:ident i:num : command => modify fun s => { s with
  ngen := { s.ngen with namePrefix := n.getId }
  auxDeclNGen := { s.auxDeclNGen with parentIdxs := [i.getNat] } }
elab "shows_names" : command => do
  let s ← get
  logInfo m!"{s.ngen.namePrefix} {s.auxDeclNGen.parentIdxs}"
-- lsp-edits: first version
import SetsNames
sets_names one 1
theorem between : 3 = 3 := rfl
shows_names
theorem last : 4 = 4 := rfl
-- lsp-edits: next version
import SetsNames
sets_names two 1
theorem between : 3 = 3 := rfl
shows_names
theorem last : 4 = 4 := rfl
-- lsp-edits: next version
import SetsNames
sets_names two 2
theorem between : 3 = 3 := rfl
shows_names
theorem last : 4 = 4 := rfl
-- lsp-edits: next version
import SetsNames
sets_names one 1
theorem between : 3 = 3 := rfl
shows_names
theorem last : 4 = 4 := rfl
