-- lsp-edits: module LongToCollect
import Lean
open Lean Elab Command
/-- A command that says so often that it uses `x` that collecting where names are used takes a while. -/
elab "uses_often " x:ident : command => liftTermElabM do
  let e ← Term.elabTerm x none
  for _ in [0:200000] do Term.addTermInfo' x e
-- lsp-edits: first version
-- spec 043 FR12: an edit comes while the references of the version before are still being collected. Its later commands
-- are taken from that version, whose references would only have to be moved, but aren't there. Who asks for all uses of
-- a name as soon as the file is processed gets this version's all the same.
import LongToCollect
set_option maxRecDepth 1000
theorem first : 1 + 1 = 2 := rfl
theorem base : 1 + 1 = 2 := rfl
uses_often base
theorem user : 1 + 1 = 2 := base
theorem last : 1 + 1 = 2 := base
-- lsp-edits: next version
-- spec 043 FR12: an edit comes while the references of the version before are still being collected. Its later commands
-- are taken from that version, whose references would only have to be moved, but aren't there. Who asks for all uses of
-- a name as soon as the file is processed gets this version's all the same.
import LongToCollect
set_option maxRecDepth 1001
theorem first : 1 + 1 = 2 := rfl
theorem base : 1 + 1 = 2 := rfl
uses_often base
theorem user : 1 + 1 = 2 := base
theorem last : 1 + 1 = 2 := base
-- lsp-edits: next version, 1 ms behind it
-- spec 043 FR12: an edit comes while the references of the version before are still being collected. Its later commands
-- are taken from that version, whose references would only have to be moved, but aren't there. Who asks for all uses of
-- a name as soon as the file is processed gets this version's all the same.
import LongToCollect
set_option maxRecDepth 1001
theorem first : 1 + 1 = 2 := rfl


theorem base : 1 + 1 = 2 := rfl
uses_often base
theorem user : 1 + 1 = 2 := base
theorem last : 1 + 1 = 2 := base
-- lsp-edits: next version
-- spec 043 FR12: an edit comes while the references of the version before are still being collected. Its later commands
-- are taken from that version, whose references would only have to be moved, but aren't there. Who asks for all uses of
-- a name as soon as the file is processed gets this version's all the same.
import LongToCollect
set_option maxRecDepth 1002
theorem first : 1 + 1 = 2 := rfl


theorem base : 1 + 1 = 2 := rfl
uses_often base
theorem user : 1 + 1 = 2 := base
theorem last : 1 + 1 = 2 := base
-- lsp-edits: next version, 1 ms behind it
-- spec 043 FR12: an edit comes while the references of the version before are still being collected. Its later commands
-- are taken from that version, whose references would only have to be moved, but aren't there. Who asks for all uses of
-- a name as soon as the file is processed gets this version's all the same.
import LongToCollect
set_option maxRecDepth 1002
theorem first : 1 + 1 = 2 := rfl

theorem base : 1 + 1 = 2 := rfl
uses_often base
theorem user : 1 + 1 = 2 := base
theorem last : 1 + 1 = 2 := base
