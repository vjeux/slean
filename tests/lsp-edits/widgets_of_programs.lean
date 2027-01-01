-- lsp-edits: module Widgets
-- spec 043 FR24: a widget that a program shows beside its goals. What it says was worked out when its command ran, so the command is given back with it below an edit that changes
-- nothing of that: always where it has no place (Mathlib's `calc` in an edit's own lines), and one with its lines where the lines stayed. One that's worked out
-- when the editor asks for it, from the file's text, is another after each edit.
import Lean
open Lean Elab Tactic Widget

@[widget_module] def panel : Widget.Module where
  javascript := "export default function () { return null }"

elab "shows " s:str : tactic => do
  savePanelWidgetInfo panel.javascriptHash (return json% { "text": $(s.getString) }) s
elab "stands_on " s:str : tactic => do
  let range := (← getFileMap).lspRangeOfStx? s
  savePanelWidgetInfo panel.javascriptHash (return json% { "range": $(range) }) s
elab "says_later " s:str : tactic => do
  let map ← getFileMap
  let line (_ : Server.RpcObjectStore) := (map.toPosition (s.raw.getPos?.getD 0)).line
  savePanelWidgetInfo panel.javascriptHash (modifyGet fun asked => (json% { "line": $(line asked) }, asked)) s
-- lsp-edits: first version
import Widgets
theorem edited : 1 + 1 = 2 := by
  rfl
theorem first : 1 + 2 = 3 := by
  shows "a text"
  rfl
theorem last : 1 + 5 = 6 := by rfl
-- lsp-edits: next version, spliced 2
import Widgets
theorem edited : 1 + 1 = 2 := by
  decide
theorem first : 1 + 2 = 3 := by
  shows "a text"
  rfl
theorem last : 1 + 5 = 6 := by rfl
-- lsp-edits: next version, spliced 2
import Widgets
theorem edited : 1 + 1 = 2 := by
  skip
  rfl
theorem first : 1 + 2 = 3 := by
  shows "a text"
  rfl
theorem last : 1 + 5 = 6 := by rfl
-- lsp-edits: next version
import Widgets
theorem edited : 1 + 1 = 2 := by
  skip
  rfl
theorem first : 1 + 2 = 3 := by
  shows "a text"
  rfl
theorem second : 1 + 3 = 4 := by
  stands_on "a line"
  rfl
theorem last : 1 + 5 = 6 := by rfl
-- lsp-edits: next version, spliced 3
import Widgets
theorem edited : 1 + 1 = 2 := by
  skip
  decide
theorem first : 1 + 2 = 3 := by
  shows "a text"
  rfl
theorem second : 1 + 3 = 4 := by
  stands_on "a line"
  rfl
theorem last : 1 + 5 = 6 := by rfl
-- lsp-edits: next version, spliced 2
import Widgets
theorem edited : 1 + 1 = 2 := by
  decide
theorem first : 1 + 2 = 3 := by
  shows "a text"
  rfl
theorem second : 1 + 3 = 4 := by
  stands_on "a line"
  rfl
theorem last : 1 + 5 = 6 := by rfl
-- lsp-edits: next version
import Widgets
theorem edited : 1 + 1 = 2 := by
  decide
theorem first : 1 + 2 = 3 := by
  shows "a text"
  rfl
theorem second : 1 + 3 = 4 := by
  stands_on "a line"
  rfl
theorem third : 1 + 4 = 5 := by
  says_later "a line"
  rfl
theorem last : 1 + 5 = 6 := by rfl
-- lsp-edits: next version
import Widgets
theorem edited : 1 + 1 = 2 := by
  exact rfl
theorem first : 1 + 2 = 3 := by
  shows "a text"
  rfl
theorem second : 1 + 3 = 4 := by
  stands_on "a line"
  rfl
theorem third : 1 + 4 = 5 := by
  says_later "a line"
  rfl
theorem last : 1 + 5 = 6 := by rfl
