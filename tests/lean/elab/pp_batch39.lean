import Lean
/-!
Spec 001 FR1: the instances of elab-decl batch 39, run from compiled callers' position (this file's
interpreted code reaches them by instance resolution): `OneLine.instMonadPrettyFormatM`
(`Format.prettyM` into the first line: plain text, a newline in the text, a hard line break, tags
closed and left open, the column), and the parenthesizer's `MonadQuotation` instance
(`getCurrMacroScope`, `getContext`, `withFreshMacroScope`, `getRef`/`withRef` through its lifted
`MonadRef`). Output compared to the reference Lean's.
-/
open Lean PrettyPrinter Std

def oneLine (f : Format) (width : Nat := 120) : String :=
  match (f.prettyM width : OneLine.M Unit).run {} with
  | .ok _ s => s!"ok col={s.column} tags={s.tags.length}: {s.line}"
  | .error _ s => s!"stopped col={s.column} tags={s.tags.length}: {s.line}"

#eval oneLine "hello world"
#eval oneLine ("first" ++ Format.line ++ "second")
#eval oneLine (Format.group ("a" ++ Format.line ++ "b"))
#eval oneLine (Format.text "text with\nnewline   \n tail")
#eval oneLine (Format.tag 3 ("tagged" ++ Format.tag 4 "inner") ++ " after")
#eval oneLine (Format.tag 5 ("open" ++ Format.line ++ "rest") ++ "x")
#eval oneLine (Format.nest 2 ("x" ++ Format.align true ++ "y")) 1
#eval oneLine (Format.joinSep ["aaaa", "bbbb", "cccc"] ("," ++ Format.line)) 6

def runP (x : ParenthesizerM String) : CoreM String := do
  let (a, _) ← (x {}).run { stxTrav := .fromSyntax .missing }
  return a

#eval runP (return s!"scope {← MonadQuotation.getCurrMacroScope}")
#eval runP (return s!"context {← MonadQuotation.getContext}")
#eval runP (MonadQuotation.withFreshMacroScope (return s!"fresh {← MonadQuotation.getCurrMacroScope}"))
#eval runP (return s!"ref {(← MonadRef.getRef).getKind}")
#eval runP (withRef (mkAtom "r") (return s!"withRef {(← MonadRef.getRef)}"))
