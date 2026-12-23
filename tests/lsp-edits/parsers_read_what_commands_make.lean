-- lsp-edits: module Parsers
import Lean
open Lean Parser Elab Command

/-- A parser that is given the parser's context, with nothing to print. -/
def reading (f : ParserContext → ParserState → ParserState) : Parser := { fn := f }
@[combinator_parenthesizer reading] def reading.parenthesizer (_ : ParserContext → ParserState → ParserState) :
    PrettyPrinter.Parenthesizer := pure ()
@[combinator_formatter reading] def reading.formatter (_ : ParserContext → ParserState → ParserState) :
    PrettyPrinter.Formatter := pure ()

/-- `n` names. -/
def names (n : Nat) (c : ParserContext) (s : ParserState) : ParserState :=
  (List.range n).foldl (fun s _ => ident.fn c s) s

def said (cmd : String) (stx : Syntax) : CommandElabM Unit := logInfo m!"{cmd} {stx.getArgs.size - 1}"

/-- `take x ..`, with as many names as the constant `arity` has characters. -/
@[command_parser] def takeCmd := leading_parser "take " >> reading fun c s =>
  let n := match c.env.find? `arity with
    | some (.defnInfo d) => match d.value with | .lit (.strVal s) => s.length | _ => 0
    | _ => 0
  names n c s
@[command_elab takeCmd] def elabTake : CommandElab := said "take"

/-- `take_ext x ..`, with as many names as the last `set_arity` said. -/
initialize arityExt : SimplePersistentEnvExtension Nat Nat ←
  registerSimplePersistentEnvExtension { addEntryFn := fun _ n => n, addImportedFn := fun _ => 1 }
elab "set_arity " n:num : command => modifyEnv (arityExt.addEntry · n.getNat)
@[command_parser] def takeExtCmd := leading_parser "take_ext " >> reading fun c s => names (arityExt.getState c.env) c s
@[command_elab takeExtCmd] def elabTakeExt : CommandElab := said "take_ext"

/-- `take_ref x ..`, with as many names as `count` holds. -/
initialize count : IO.Ref Nat ← IO.mkRef 1
unsafe def countNowUnsafe (_ : ParserContext) : Nat := unsafeBaseIO count.get
@[implemented_by countNowUnsafe] opaque countNow (c : ParserContext) : Nat
@[command_parser] def takeRefCmd := leading_parser "take_ref " >> reading fun c s => names (countNow c) c s
@[command_elab takeRefCmd] def elabTakeRef : CommandElab := said "take_ref"
-- lsp-edits: first version
import Parsers
-- spec 043 FR22: parsers of a program that read what a command above them made: a constant, an extension's state, a
-- reference. After an edit of that command, Lean parses the commands below it again.
-- lsp-edits: after the same edits

theorem first (a : Nat) (h : a = 1) : 1 = a := by simp [h]

noncomputable def arity : String := "a"

theorem between (a b : Nat) : a + b = b + a := by omega

take a b

run_cmd count.set 1

take_ref a b

set_arity 1

take_ext a b

theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import Parsers
-- spec 043 FR22: parsers of a program that read what a command above them made: a constant, an extension's state, a
-- reference. After an edit of that command, Lean parses the commands below it again.
-- lsp-edits: after the same edits

theorem first (a : Nat) (h : a = 1) : 1 = a := by simp [h]

noncomputable def arity : String := "bb"

theorem between (a b : Nat) : a + b = b + a := by omega

take a b

run_cmd count.set 1

take_ref a b

set_arity 1

take_ext a b

theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import Parsers
-- spec 043 FR22: parsers of a program that read what a command above them made: a constant, an extension's state, a
-- reference. After an edit of that command, Lean parses the commands below it again.
-- lsp-edits: after the same edits

theorem first (a : Nat) (h : a = 1) : 1 = a := by simp [h]

noncomputable def arity : String := "bb"

theorem between (a b : Nat) : a + b = b + a := by omega

take a b

run_cmd count.set 2

take_ref a b

set_arity 1

take_ext a b

theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import Parsers
-- spec 043 FR22: parsers of a program that read what a command above them made: a constant, an extension's state, a
-- reference. After an edit of that command, Lean parses the commands below it again.
-- lsp-edits: after the same edits

theorem first (a : Nat) (h : a = 1) : 1 = a := by simp [h]

noncomputable def arity : String := "bb"

theorem between (a b : Nat) : a + b = b + a := by omega

take a b

run_cmd count.set 2

take_ref a b

set_arity 2

take_ext a b

theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version, spliced
import Parsers
-- spec 043 FR22: parsers of a program that read what a command above them made: a constant, an extension's state, a
-- reference. After an edit of that command, Lean parses the commands below it again.
-- lsp-edits: after the same edits

theorem first (a : Nat) (h : a = 1) : 1 = a := by (simp [h])

noncomputable def arity : String := "bb"

theorem between (a b : Nat) : a + b = b + a := by omega

take a b

run_cmd count.set 2

take_ref a b

set_arity 2

take_ext a b

theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import Parsers
-- spec 043 FR22: parsers of a program that read what a command above them made: a constant, an extension's state, a
-- reference. After an edit of that command, Lean parses the commands below it again.
-- lsp-edits: after the same edits

theorem first (a : Nat) (h : a = 1) : 1 = a := by simp [h]

noncomputable def arity : String := "a"

theorem between (a b : Nat) : a + b = b + a := by omega

take a b

run_cmd count.set 1

take_ref a b

set_arity 1

take_ext a b

theorem last (n : Nat) : n + 0 = n := rfl
