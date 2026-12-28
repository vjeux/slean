-- lsp-edits: module Attributes
-- spec 043 FR35: an attribute of a program's that adds a declaration and says where it stands, as Mathlib's `to_additive`, `simps` and `alias` do. Lean's function
-- for that is compiled again for the program's monad: it asks where the syntax stands, and hands that to another one, which makes a range of it. An edit above changes
-- nothing else of what's added than the range, which moves with it. (`stands` defines what it finds: a message with a line in it would be a reason of its own.)
import Lean
open Lean Elab Command Meta

/-- `@[copied as n]`: the theorem a second time, under the name `n`, which stands where the attribute does. -/
syntax (name := copied) "copied " &"as " ident : attr
initialize registerBuiltinAttribute {
  name := `copied
  descr := "the theorem a second time"
  add := fun decl stx _ => do
    let info ← getConstInfo decl
    let name := (← getCurrNamespace) ++ stx[2].getId
    let value := .const decl (info.levelParams.map .param)
    addDecl (.thmDecl { name, levelParams := info.levelParams, type := info.type, value })
    addDeclarationRangesFromSyntax name stx stx[2] }

elab "stands " n:ident x:ident : command => do
  let range ← findDeclarationRanges? x.getId
  let at_ := range.map fun r => (r.range.pos.line, r.selectionRange.pos.line, r.selectionRange.pos.column)
  elabCommand (← `(def $n : String := $(quote s!"{at_}")))
-- lsp-edits: first version
import Attributes
theorem edited : 1 + 1 = 2 := by
  rfl
@[copied as second] theorem first : 1 + 2 = 3 := rfl
theorem beside : 2 = 2 := rfl
@[copied as fourth]
theorem third : 1 + 3 = 4 := rfl
stands second_stands second
stands fourth_stands fourth
#eval (second_stands, fourth_stands)
theorem last : 1 + 3 = 4 := fourth
-- lsp-edits: next version, spliced 7
import Attributes
theorem edited : 1 + 1 = 2 := by
  decide
@[copied as second] theorem first : 1 + 2 = 3 := rfl
theorem beside : 2 = 2 := rfl
@[copied as fourth]
theorem third : 1 + 3 = 4 := rfl
stands second_stands second
stands fourth_stands fourth
#eval (second_stands, fourth_stands)
theorem last : 1 + 3 = 4 := fourth
-- lsp-edits: next version, spliced 3
import Attributes
theorem edited : 1 + 1 = 2 := by
  skip
  rfl
@[copied as second] theorem first : 1 + 2 = 3 := rfl
theorem beside : 2 = 2 := rfl
@[copied as fourth]
theorem third : 1 + 3 = 4 := rfl
stands second_stands second
stands fourth_stands fourth
#eval (second_stands, fourth_stands)
theorem last : 1 + 3 = 4 := fourth
-- lsp-edits: next version, spliced 7
import Attributes
theorem edited : 1 + 1 = 2 := by
  skip
  exact rfl
@[copied as second] theorem first : 1 + 2 = 3 := rfl
theorem beside : 2 = 2 := rfl
@[copied as fourth]
theorem third : 1 + 3 = 4 := rfl
stands second_stands second
stands fourth_stands fourth
#eval (second_stands, fourth_stands)
theorem last : 1 + 3 = 4 := fourth
-- lsp-edits: next version, spliced 3
import Attributes
theorem edited : 1 + 1 = 2 := by
  rfl
@[copied as second] theorem first : 1 + 2 = 3 := rfl
theorem beside : 2 = 2 := rfl
@[copied as fourth]
theorem third : 1 + 3 = 4 := rfl
stands second_stands second
stands fourth_stands fourth
#eval (second_stands, fourth_stands)
theorem last : 1 + 3 = 4 := fourth
