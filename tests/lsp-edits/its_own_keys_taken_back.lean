-- lsp-edits: module OwnTakenBack
-- spec 043 FR31: what a command wrote under a key is its own until it takes it back. What it reads there then was
-- there before it.
import Lean
open Lean Elab Command
initialize mapped : MapDeclarationExtension Nat ← mkMapDeclarationExtension
initialize tagged : TagDeclarationExtension ← mkTagDeclarationExtension
def define (name : Name) (found : String) : CommandElabM Unit := do
  elabCommand (← `(def $(mkIdent name) : String := $(quote found)))
elab "leaves " n:num : command => modifyEnv (mapped.insert · `below n.getNat)
elab "tags " n:num : command => do if n.getNat == 5 then modifyEnv (tagged.tag · `below)
elab "map_after_taking_back" : command => do
  let before ← getEnv
  modifyEnv (mapped.insert · `below 1 (allowOverwrite := true))
  setEnv before
  define `found s!"{mapped.find? (← getEnv) `below}"
elab "tag_after_taking_back" : command => do
  let before ← getEnv
  modifyEnv (tagged.tag · `below)
  setEnv before
  define `tag s!"{tagged.isTagged (← getEnv) `below}"
-- lsp-edits: first version
import OwnTakenBack
leaves 5
tags 5

theorem between : 1 + 1 = 2 := rfl
map_after_taking_back
theorem it_is : found = "(some 5)" := rfl
tag_after_taking_back
theorem is_tagged : tag = "true" := rfl
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import OwnTakenBack
leaves 6
tags 5

theorem between : 1 + 1 = 2 := rfl
map_after_taking_back
theorem it_is : found = "(some 5)" := rfl
tag_after_taking_back
theorem is_tagged : tag = "true" := rfl
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import OwnTakenBack
leaves 5
tags 5

theorem between : 1 + 1 = 2 := rfl
map_after_taking_back
theorem it_is : found = "(some 5)" := rfl
tag_after_taking_back
theorem is_tagged : tag = "true" := rfl
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import OwnTakenBack
leaves 5
tags 6

theorem between : 1 + 1 = 2 := rfl
map_after_taking_back
theorem it_is : found = "(some 5)" := rfl
tag_after_taking_back
theorem is_tagged : tag = "true" := rfl
theorem last (n : Nat) : n + 0 = n := rfl
