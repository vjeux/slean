import Lean
/-!
Spec 001 FR1: the PrettyPrinter.Basic, Formatter and Parenthesizer entries of elab-decl batch 37,
run from compiled callers' position (this file's interpreted code calls the exported functions):
`runForNodeKind` (a kind with a formatter, a `syntax` kind interpreted from its `ParserDescr`, an
unknown constant, a constant that is no `ParserDescr`), `FormatterM.orElse` and `ParenthesizerM.orElse` (backtracking restores the
state; other exceptions pass), their `OrElse` instances, `Parenthesizer.liftCoreM`,
`OneLine.continuation`. Output compared to the reference Lean's.
-/
open Lean PrettyPrinter

syntax (name := batch37kw) "batch37kw" : term

#eval OneLine.continuation

unsafe def runKind (k : Name) : CoreM Unit := do
  try
    let _ ← runForNodeKind formatterAttribute k Formatter.interpretParserDescr'
    IO.println s!"{k}: found"
  catch e => IO.println s!"{k}: {← e.toMessageData.toString}"

#eval runKind `Lean.Parser.Term.app
#eval runKind `batch37kw
#eval runKind `noSuchKind
#eval runKind ``Nat.add

def runF (x : FormatterM Nat) : CoreM (Nat × Nat) := do
  let (a, s) ← (x { options := {}, table := {} }).run { stxTrav := .fromSyntax .missing, stack := #[] }
  return (a, s.stack.size)

#eval runF (FormatterM.orElse (do modify fun s => { s with stack := s.stack.push "x" }; throw (.internal backtrackExceptionId))
  (fun _ => return 7))
#eval runF ((do modify fun s => { s with stack := s.stack.push "x" }; throw (.internal backtrackExceptionId)) <|>
  (do modify fun s => { s with stack := s.stack.push "y" }; return 8))
#eval show CoreM Unit from do
  try
    let r ← runF (FormatterM.orElse (throwError "boom") (fun _ => return 9))
    IO.println s!"{r}"
  catch e => IO.println s!"caught: {← e.toMessageData.toString}"

def runP (x : ParenthesizerM Nat) : CoreM (Nat × Bool) := do
  let (a, s) ← (x {}).run { stxTrav := .fromSyntax .missing }
  return (a, s.contPrec.isSome)

#eval runP (ParenthesizerM.orElse (do modify fun s => { s with contPrec := some 5 }; throw (.internal backtrackExceptionId))
  (fun _ => return 1))
#eval runP ((do modify fun s => { s with contPrec := some 5 }; throw (.internal backtrackExceptionId)) <|> return 2)
#eval runP (Parenthesizer.liftCoreM (return 3))
