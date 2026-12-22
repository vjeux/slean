import Lean
/-!
A formatter or a parenthesizer meets syntax that no parser made: a missing node, an identifier where an atom belongs, a
node of the right kind without its children. It throws, and says what it met.
-/
open Lean PrettyPrinter
def odd : List (String × Syntax) :=
  let node (k : Name) (args : Array Syntax) := Syntax.node .none k args
  [("missing", Syntax.missing), ("an atom", Syntax.atom .none "x"), ("an identifier", (mkIdent `a.b).raw), ("an anonymous identifier", (mkIdent .anonymous).raw)]
  ++ [`ident, `num, `str, `name, `null, `Lean.Parser.Term.app].flatMap fun k =>
    [(s!"{k} of a missing node", node k #[.missing]), (s!"{k} of an identifier", node k #[(mkIdent `a).raw]), (s!"{k} of two atoms", node k #[.atom .none "7", .atom .none "8"])]
def say {α : Type} (what : String) (act : CoreM α) (text : α → String) : CoreM Unit := do
  let t ← try text <$> act catch e => pure s!"throws {← e.toMessageData.toString}"
  IO.println s!"{what}: {t}"
def formatters : List (String × Formatter) := [("identNoAntiquot", Formatter.identNoAntiquot.formatter), ("rawIdentNoAntiquot", Formatter.rawIdentNoAntiquot.formatter),
  ("identEq", Formatter.identEq.formatter `a), ("visitAtom", Formatter.visitAtom .anonymous), ("visitAtom num", Formatter.visitAtom `num), ("visitAtom ident", Formatter.visitAtom `ident),
  ("numLit", Formatter.numLitNoAntiquot.formatter), ("strLit", Formatter.strLitNoAntiquot.formatter), ("nameLit", Formatter.nameLitNoAntiquot.formatter),
  ("symbol", Formatter.symbolNoAntiquot.formatter "x"), ("nonReservedSymbol", Formatter.nonReservedSymbolNoAntiquot.formatter "x"),
  ("term", Formatter.categoryFormatter `term), ("app", Parser.Term.app.formatter)]
def parenthesizers : List (String × Parenthesizer) := [("ident", Parenthesizer.identNoAntiquot.parenthesizer), ("numLit", Parenthesizer.numLitNoAntiquot.parenthesizer),
  ("symbol", Parenthesizer.symbolNoAntiquot.parenthesizer "x"), ("term", Parenthesizer.categoryParser.parenthesizer `term 0), ("app", Parser.Term.app.parenthesizer)]
#eval show CoreM Unit from do
  for (n, f) in formatters do for (what, s) in odd do say s!"{n}, {what}" (format f s) (·.pretty)
  for (n, p) in parenthesizers do for (what, s) in odd do say s!"parenthesizer of {n}, {what}" (parenthesize p s) toString
  for (what, s) in odd do
    say s!"ppTerm, {what}" (ppTerm ⟨s⟩) (·.pretty)
    say s!"ppCommand, {what}" (ppCommand ⟨s⟩) (·.pretty)
    say s!"a message, {what}" (do (m!"<{s}>" : MessageData).toString) id
