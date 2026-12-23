-- lsp-edits: module TextParsers
import Lean
open Lean Parser Elab Command

/-- A parser that is given the parser's context, with nothing to print. -/
def readingText (f : ParserContext → ParserState → ParserState) : Parser := { fn := f }
@[combinator_parenthesizer readingText]
def readingText.parenthesizer (_ : ParserContext → ParserState → ParserState) :
    PrettyPrinter.Parenthesizer := pure ()
@[combinator_formatter readingText]
def readingText.formatter (_ : ParserContext → ParserState → ParserState) :
    PrettyPrinter.Formatter := pure ()

/-- `n` names. -/
def textNames (n : Nat) (c : ParserContext) (s : ParserState) : ParserState :=
  (List.range n).foldl (fun s _ => ident.fn c s) s

def saidText (cmd : String) (stx : Syntax) : CommandElabM Unit :=
  logInfo m!"{cmd} {stx.getArgs.size - 1}"

/-- As many names as the file's text gives it. -/
@[command_parser] def takeTextCmd := leading_parser "take_text " >> readingText fun c s =>
  textNames (c.inputString.splitOn "only").length c s
@[command_elab takeTextCmd] def elabTakeText : CommandElab := saidText "take_text"

/-- One name for a short file, two once an edit above makes it longer. -/
@[command_parser] def takeEndCmd := leading_parser "take_end " >> readingText fun c s =>
  textNames (if c.endPos.byteIdx > 245 then 2 else 1) c s
@[command_elab takeEndCmd] def elabTakeEnd : CommandElab := saidText "take_end"
-- lsp-edits: first version
import TextParsers
-- spec 043 FR23: a parser that reads the whole text from its context, and where that text ends.

theorem edited (n : Nat) : n + 0 = n := by simp

take_text a b

take_end a b

theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import TextParsers
-- spec 043 FR23: a parser that reads the whole text from its context, and where that text ends.

theorem edited (n : Nat) : n + 0 = n := by simp only [Nat.add_zero]

take_text a b

take_end a b

theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import TextParsers
-- spec 043 FR23: a parser that reads the whole text from its context, and where that text ends.

theorem edited (n : Nat) : n + 0 = n := by simp

take_text a b

take_end a b

theorem last (n : Nat) : n + 0 = n := rfl
