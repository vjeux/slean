-- lsp-edits: module Reads
-- spec 043 FR39: a syntax command that runs again puts the same parser in by its name, but the parser is made of another one, which an edit has changed. Who reads text by it gets something else.
import Lean
open Lean Elab Command
/-- What the category `kind` makes of `text`, as a theorem's statement. -/
elab "reads " kind:ident text:str " as " y:ident : command => do
  let says := match Parser.runParserCategory (← getEnv) kind.getId text.getString with
    | .ok stx => toString stx.getNumArgs ++ toString (stx.reprint.getD "")
    | .error _ => "nothing"
  elabCommand (← `(theorem $y : $(quote says) = $(quote says) := rfl))
-- lsp-edits: first version
import Reads
declare_syntax_cat thing
syntax word := "small"
theorem a : 1 + 1 = 2 := rfl
syntax "one" word : thing
theorem b : 1 + 1 = 2 := rfl
reads thing "one small" as small
theorem c : 1 + 1 = 2 := rfl
reads thing "one large" as large
theorem d : 1 + 1 = 2 := rfl
#check small
#check large
-- lsp-edits: next version
import Reads
declare_syntax_cat thing
syntax word := "large"
theorem a : 1 + 1 = 2 := rfl
syntax "one" word : thing
theorem b : 1 + 1 = 2 := rfl
reads thing "one small" as small
theorem c : 1 + 1 = 2 := rfl
reads thing "one large" as large
theorem d : 1 + 1 = 2 := rfl
#check small
#check large
-- lsp-edits: next version
import Reads
declare_syntax_cat thing
syntax word := "small"
theorem a : 1 + 1 = 2 := rfl
syntax "one" word : thing
theorem b : 1 + 1 = 2 := rfl
reads thing "one small" as small
theorem c : 1 + 1 = 2 := rfl
reads thing "one large" as large
theorem d : 1 + 1 = 2 := rfl
#check small
#check large
