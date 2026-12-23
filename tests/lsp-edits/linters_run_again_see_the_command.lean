-- lsp-edits: module Looks
import Lean
open Lean Elab Command

register_option looks.at : Nat := { defValue := 0 }

/-- How often a declaration was linted, so that a linter's message is another one each time it runs. -/
initialize runs : IO.Ref (NameMap Nat) ← IO.mkRef {}

/-- Says all that a linter can see of a command: its text, the messages of its proof too, its scope, its info trees. -/
initialize addLinter { run := fun stx => do
  let some id := (stx.find? (·.isOfKind ``Parser.Command.declId)).map (·[0]) | return
  runs.modify fun m => m.insert id.getId (m.getD id.getId 0 + 1)
  let map ← getFileMap
  let text := match stx.getRange? with
    | some r => String.Pos.Raw.extract map.source r.start r.stop
    | none => "none"
  let mut said := #[]
  for m in (← get).messages.toList do said := said.push s!"{m.pos.line}:{m.pos.column} {(← m.toString).trimAscii}"
  let scope ← getScope
  let mut nodes : Nat := 0
  for t in ← getInfoTrees do
    nodes := nodes + (t.foldInfo (init := 0) fun _ _ (n : Nat) => n + 1)
  let line := id.getPos?.map (map.toPosition · |>.line)
  logInfoAt id m!"{(← runs.get).getD id.getId 0}: {repr text}\nat line {line}, says {said}\nin {scope.currNamespace}, open \
    {scope.openDecls.map toString}, looks.at {looks.at.get scope.opts}, variables {scope.varDecls.size}, {nodes} infos" }
-- lsp-edits: first version
import Looks
-- spec 043 FR21: linters that run again without their command see all of it that they saw: its text at its new place, the
-- messages of its elaboration and of its proof, its scope and its info trees.
-- lsp-edits: after the same edits

theorem edited (a : Nat) (h : a = 1) : 1 = a := by simp [h]

namespace Inner
open Nat
set_option looks.at 7
variable (k : Nat)

theorem later (a b : Nat) : a + b = b + a := by
  have unused : a = a := rfl
  omega

theorem unproved (n : Nat) : n + k = 5 := by
  have : n = n := rfl
  sorry

theorem wrong (n : Nat) : n = n + 1 := by
  omega

def value (n : Nat) : Nat := n + k + undefined

end Inner

theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version, spliced
import Looks
-- spec 043 FR21: linters that run again without their command see all of it that they saw: its text at its new place, the
-- messages of its elaboration and of its proof, its scope and its info trees.
-- lsp-edits: after the same edits

theorem edited (a : Nat) (h : a = 1) : 1 = a := by (simp [h])

namespace Inner
open Nat
set_option looks.at 7
variable (k : Nat)

theorem later (a b : Nat) : a + b = b + a := by
  have unused : a = a := rfl
  omega

theorem unproved (n : Nat) : n + k = 5 := by
  have : n = n := rfl
  sorry

theorem wrong (n : Nat) : n = n + 1 := by
  omega

def value (n : Nat) : Nat := n + k + undefined

end Inner

theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version, spliced
import Looks
-- spec 043 FR21: linters that run again without their command see all of it that they saw: its text at its new place, the
-- messages of its elaboration and of its proof, its scope and its info trees.
-- lsp-edits: after the same edits

theorem edited (a : Nat) (h : a = 1) : 1 = a := by
  simp [h]

namespace Inner
open Nat
set_option looks.at 7
variable (k : Nat)

theorem later (a b : Nat) : a + b = b + a := by
  have unused : a = a := rfl
  omega

theorem unproved (n : Nat) : n + k = 5 := by
  have : n = n := rfl
  sorry

theorem wrong (n : Nat) : n = n + 1 := by
  omega

def value (n : Nat) : Nat := n + k + undefined

end Inner

theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version, spliced
import Looks
-- spec 043 FR21: linters that run again without their command see all of it that they saw: its text at its new place, the
-- messages of its elaboration and of its proof, its scope and its info trees.
-- lsp-edits: after the same edits

theorem edited (a : Nat) (h : a = 1) : 1 = a := by


  -- lines
  (simp [h])

namespace Inner
open Nat
set_option looks.at 7
variable (k : Nat)

theorem later (a b : Nat) : a + b = b + a := by
  have unused : a = a := rfl
  omega

theorem unproved (n : Nat) : n + k = 5 := by
  have : n = n := rfl
  sorry

theorem wrong (n : Nat) : n = n + 1 := by
  omega

def value (n : Nat) : Nat := n + k + undefined

end Inner

theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import Looks
-- spec 043 FR21: linters that run again without their command see all of it that they saw: its text at its new place, the
-- messages of its elaboration and of its proof, its scope and its info trees.
-- lsp-edits: after the same edits

theorem edited (a : Nat) (h : a = 1) : 1 = a := by
  simp [h]

namespace Inner
open Nat
set_option looks.at 8
variable (k : Nat)

theorem later (a b : Nat) : a + b = b + a := by
  have unused : a = a := rfl
  omega

theorem unproved (n : Nat) : n + k = 5 := by
  have : n = n := rfl
  sorry

theorem wrong (n : Nat) : n = n + 1 := by
  omega

def value (n : Nat) : Nat := n + k + undefined

end Inner

theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version, spliced
import Looks
-- spec 043 FR21: linters that run again without their command see all of it that they saw: its text at its new place, the
-- messages of its elaboration and of its proof, its scope and its info trees.
-- lsp-edits: after the same edits

theorem edited (a : Nat) (h : a = 1) : 1 = a := by simp [h]

namespace Inner
open Nat
set_option looks.at 8
variable (k : Nat)

theorem later (a b : Nat) : a + b = b + a := by
  have unused : a = a := rfl
  omega

theorem unproved (n : Nat) : n + k = 5 := by
  have : n = n := rfl
  sorry

theorem wrong (n : Nat) : n = n + 1 := by
  omega

def value (n : Nat) : Nat := n + k + undefined

end Inner

theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import Looks
-- spec 043 FR21: linters that run again without their command see all of it that they saw: its text at its new place, the
-- messages of its elaboration and of its proof, its scope and its info trees.
-- lsp-edits: after the same edits

theorem edited (a : Nat) (h : a = 1) : 1 = a := by simp [h]

namespace Inner
open Nat
set_option looks.at 7
variable (k : Nat)

theorem later (a b : Nat) : a + b = b + a := by
  have unused : a = a := rfl
  omega

theorem unproved (n : Nat) : n + k = 5 := by
  have : n = n := rfl
  sorry

theorem wrong (n : Nat) : n = n + 1 := by
  omega

def value (n : Nat) : Nat := n + k + undefined

end Inner

theorem last (n : Nat) : n + 0 = n := rfl
