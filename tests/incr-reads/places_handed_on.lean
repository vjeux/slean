-- spec 043 FR35: a command whose code asks where a syntax of its own stands, only to hand that to one of Lean's functions that makes a line or a declaration's
-- range of it, asks for no byte: a line changes where lines above it come or go, and a range moves with the edit, unless somebody looks at it.
-- Whoever does anything else with a place, or asks for one that isn't its own or by another map than the file's, asks for a byte. (The same of what
-- isn't in the file at all, and of a command's context, which is copied with the byte that the command begins at.)
import Lean
open Lean Elab Command Meta

unsafe def askThe (f : Name) (w : Syntax) : CommandElabM Unit := do
  let f ← liftCoreM <| evalConst (Syntax → CommandElabM String) f
  discard <| f w
@[implemented_by askThe] opaque ask (f : Name) (w : Syntax) : CommandElabM Unit
elab "ask " f:ident w:ident : command => ask f.getId w

variable (further : Nat)

/-! Handed on. -/

def lineOf (w : Syntax) : CommandElabM String := do
  let some at_ := w.getPos? | return ""
  return s!"{((← getFileMap).toPosition at_).line}"
-- reads: no byte
ask lineOf abc
-- reads: a place
ask lineOf abc

def lastLineOf (w : Syntax) : CommandElabM String := do
  let some at_ := w.getTailPos? | return ""
  return s!"{((← getFileMap).toPosition at_).line}"
-- reads: no byte
ask lastLineOf abc

def editorsLineOf (w : Syntax) : CommandElabM String := do
  let some at_ := w.getPos? | return ""
  return s!"{((← getFileMap).utf8PosToLspPos at_).line}"
-- (slean has `utf8PosToLspPos` from Lean 4.36 on: before, Lean's own code goes through the file's text here)
-- reads: a byte
ask editorsLineOf abc

def editorsRangeOf (w : Syntax) : CommandElabM String := do
  let some r := w.getRange? | return ""
  return s!"{((← getFileMap).utf8RangeToLspRange r).start.line}"
-- reads: no byte
ask editorsRangeOf abc

def editorsRangeAtOnce (w : Syntax) : CommandElabM String := do
  return s!"{((← getFileMap).lspRangeOfStx? w).map (·.start.line)}"
-- reads: no byte
ask editorsRangeAtOnce abc

def rangeOf (w : Syntax) : CommandElabM String := do
  return if (← getDeclarationRange? w).isSome then "one" else "none"
-- reads: no place
ask rangeOf abc

def rangesLine (w : Syntax) : CommandElabM String := do
  return s!"{(← getDeclarationRange? w).map (·.pos.line)}"
-- reads: no byte
ask rangesLine abc
-- reads: a place
ask rangesLine abc

def declares (w : Syntax) : CommandElabM String := do
  addDeclarationRangesFromSyntax `ask w
  return ""
-- (before Lean 4.36 `addDeclarationRanges` doesn't ask if the name has a range by now, so it can put this one in the place of another)
-- reads: a place
ask declares abc

/-! The same by code that's compiled just in time, since it runs so often. -/

def often (f : Syntax → CommandElabM String) (w : Syntax) : CommandElabM String := do
  for _ in [0:20000] do discard <| f w
  return ""
def lineOften := often lineOf
-- reads: no byte
ask lineOften abc
def editorsRangeOften := often editorsRangeOf
-- reads: no byte
ask editorsRangeOften abc
def rangeOften := often rangeOf
-- reads: no place
ask rangeOften abc

/-! One handed on, and then another one that isn't: each of the functions that give one. -/

def handedOnAndNot (first then_ : Syntax → CommandElabM String) (w : Syntax) : CommandElabM String := do
  return (← first w) ++ (← then_ w)
def startOf (w : Syntax) : CommandElabM String := do return s!"{w.getPos?.map (·.byteIdx)}"
def lineAndStart := handedOnAndNot lineOf startOf
-- reads: a byte
ask lineAndStart abc
def lastLineAndStart := handedOnAndNot lastLineOf startOf
-- reads: a byte
ask lastLineAndStart abc
def editorsRangeAndStart := handedOnAndNot editorsRangeOf startOf
-- reads: a byte
ask editorsRangeAndStart abc
def rangeAndStart := handedOnAndNot rangeOf startOf
-- reads: a byte
ask rangeAndStart abc

/-! Not only that. -/

def lineAndByte (w : Syntax) : CommandElabM String := do
  let some at_ := w.getPos? | return ""
  return s!"{((← getFileMap).toPosition at_).line} {at_.byteIdx}"
-- reads: a byte
ask lineAndByte abc

def onALineOfOne (w : Syntax) : CommandElabM String := do
  let some at_ := w.getPos? | return ""
  let map ← getFileMap
  return if at_.byteIdx < 10 then s!"{(map.toPosition at_).line}" else ""
-- reads: a byte
ask onALineOfOne abc

def lineAbove (w : Syntax) : CommandElabM String := do
  let some at_ := w.getPos? | return ""
  return s!"{((← getFileMap).toPosition ⟨at_.byteIdx - 100⟩).line}"
-- reads: a byte
ask lineAbove abc

/-! Not its own, or not by the file's map. -/

def variablesLine (_ : Syntax) : CommandElabM String := do
  let some v := (← getScope).varDecls[0]? | return ""
  lineOf v.raw
-- reads: a byte
ask variablesLine abc

def variablesRange (_ : Syntax) : CommandElabM String := do
  let some v := (← getScope).varDecls[0]? | return ""
  rangeOf v.raw
-- reads: a byte
ask variablesRange abc

def columnByOneLine (w : Syntax) : CommandElabM String := do
  let some at_ := w.getPos? | return ""
  let map : FileMap := { (← getFileMap) with positions := #[0, ⟨1000000⟩] }
  return s!"{(map.toPosition at_).column}"
-- reads: a byte
ask columnByOneLine abc

/-! No place in the file. -/

def aPiece (_ : Syntax) : CommandElabM String := do
  let piece := "a text of its own".toRawSubstring.drop 2
  return s!"{piece.startPos.byteIdx} {piece.takeWhile (· != ' ')}"
-- reads: no place
ask aPiece abc

def aPieceOfTheFile (w : Syntax) : CommandElabM String := do
  let .ident _ piece _ _ := w | return ""
  return s!"{piece.startPos.byteIdx}"
-- reads: a byte
ask aPieceOfTheFile abc

def atAnotherRef (w : Syntax) : CommandElabM String := withRef w do return s!"{← getCurrMacroScope}"
-- reads: no place
ask atAnotherRef abc

def beginsAt (w : Syntax) : CommandElabM String := withRef w do return s!"{(← read).cmdPos.byteIdx}"
-- reads: a byte
ask beginsAt abc
