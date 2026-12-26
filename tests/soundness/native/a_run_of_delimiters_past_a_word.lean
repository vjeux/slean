-- min-lean: 4.37.0 (whose Markdown parser this is)
module
import all Lean.Data.Markdown.Parser.Emphasis
import Lean.Data.Markdown
open Lean Markdown

/-! spec 002 FR35: how many characters a run of `*`, `_` or `$` has is a number of any size where a proof names one. slean 1.12.0
kept it as a machine word, so 2^63 of them were 2^63 - 1 to the program, which leave another rest by three, and 2^64 were 2^64 - 1.
Each function that takes such a number has a proof of `False` here. -/

def text : String.Slice := "*".toSlice
def none' : text.Subslice := subsliceClamped text.startPos text.startPos
def run (n : Nat) (ch : Char := '*') : DelimSequence text := { startPos := text.startPos, ch, origLen := n, canOpen := true, canClose := false }
def opened (remaining : Nat) : DelimiterMatchState text :=
  { delimiters := #[{ ch := '*', startPos := text.startPos, origLen := 1, remaining, canClose := true, outIdx := 0 }], output := #[.text none']
    mathOpeners := #[], openersBottom := .replicate 12 0 }
def after (act : DelimM text Unit) (remaining : Nat := 1) : DelimiterMatchState text :=
  (act.run { refs := {}, src := .ofLines (.singleton none'), extensions := {} } |>.run (opened remaining)).2
def total (l : List Nat) : Nat := l.foldl (· + ·) 0

theorem bottomKey_more : (bottomKey (run (2 ^ 63))).val ≠ 5 := by native_decide
theorem bottomKey_is : (bottomKey (run (2 ^ 63))).val = 5 := by decide +kernel
theorem bottomKey_no : False := bottomKey_more bottomKey_is
#print axioms bottomKey_no

def openDelimiter' : Nat := total ((after (openDelimiter '_' text.startPos (2 ^ 64) 1 true)).delimiters.map (·.origLen)).toList
theorem openDelimiter_more : openDelimiter' ≠ 2 ^ 64 + 1 := by native_decide
theorem openDelimiter_is : openDelimiter' = 2 ^ 64 + 1 := by decide +kernel
theorem openDelimiter_no : False := openDelimiter_more openDelimiter_is
#print axioms openDelimiter_no

def closeMatched' : Nat := total ((after (closeMatched 1 none' none') (2 ^ 64 + 3)).delimiters.map (·.remaining)).toList
theorem closeMatched_more : closeMatched' ≠ 2 ^ 64 + 2 := by native_decide
theorem closeMatched_is : closeMatched' = 2 ^ 64 + 2 := by decide +kernel
theorem closeMatched_no : False := closeMatched_more closeMatched_is
#print axioms closeMatched_no

def processDelimSequence' : Nat := total ((after (processDelimSequence (run (2 ^ 64)))).delimiters.map (·.origLen)).toList
theorem processDelimSequence_more : processDelimSequence' ≠ 2 ^ 64 + 1 := by native_decide
theorem processDelimSequence_is : processDelimSequence' = 2 ^ 64 + 1 := by decide +kernel
theorem processDelimSequence_no : False := processDelimSequence_more processDelimSequence_is
#print axioms processDelimSequence_no

def processMathSequence' : Nat := total ((after (processMathSequence (run (2 ^ 64) '$'))).mathOpeners.map (·.2.1)).toList
theorem processMathSequence_more : processMathSequence' ≠ 2 ^ 64 := by native_decide
theorem processMathSequence_is : processMathSequence' = 2 ^ 64 := by decide +kernel
theorem processMathSequence_no : False := processMathSequence_more processMathSequence_is
#print axioms processMathSequence_no
