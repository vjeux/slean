import Lean.Data.Markdown.InlineSource
import Lean.Data.Markdown.Text
import Lean.Data.Markdown.Unicode.CaseFolding
import Lean.Data.Markdown.Unicode.CharacterClasses

/-!
spec 036 FR5: Lean v4.37.0's `Lean.Data.Markdown` foundations, which slean ports to Rust:
`Unicode.CharacterClasses`, `Unicode.CaseFolding`, `Text`, `Lines` and `InlineSource`. Every
public function runs through Lean here, on slices that do not start at their string's start, and
the output is compared with stock Lean's.
-/

open Lean.Markdown

/-! ## Character classes -/

/-- The runs of code points below `n` (surrogates excluded) that satisfy `p`, as `(first, last)`. -/
def runs (p : Char → Bool) (n : Nat) : Array (Nat × Nat) := Id.run do
  let mut out : Array (Nat × Nat) := #[]
  let mut start : Option Nat := none
  for i in [0:n] do
    let ok := (i < 0xD800 || 0xDFFF < i) && p (Char.ofNat i)
    match start, ok with
    | none, true => start := some i
    | some a, false =>
      out := out.push (a, i - 1)
      start := none
    | _, _ => pure ()
  if let some a := start then
    out := out.push (a, n - 1)
  return out

#eval (runs isUnicodePunctuation 0x20000).size
#eval runs isUnicodePunctuation 0x20000
#eval [0x1FBFB, 0x1FFFF, 0x20000, 0xE0001, 0xF0000, 0x10FFFF].map
  fun n => isUnicodePunctuation (Char.ofNat n)
#eval runs isUnicodeWhitespace 0x10000
#eval [0x85, 0x180E, 0x200B, 0x2028, 0x2029, 0xFEFF].map fun n => isUnicodeWhitespace (Char.ofNat n)

/-! ## Case folding -/

/-- The characters below `n` that `caseFold` changes, with the code points of their foldings. -/
def foldings (n : Nat) : Array (Nat × List Nat) := Id.run do
  let mut out := #[]
  for i in [0:n] do
    if i < 0xD800 || 0xDFFF < i then
      let c := Char.ofNat i
      let f := caseFold c
      if f != String.singleton c then
        out := out.push (i, f.toList.map Char.toNat)
  return out

#eval (foldings 0x20000).size
#eval foldings 0x20000
#eval pushCaseFolded "Straße " 'ẞ'
#eval "ΣΊΣΥΦΟΣ ﬁnal ΐ Kelvin \u212A Ohm \u2126 ᾼ Ÿ ſ 𝾕".foldl pushCaseFolded ""

/-! ## Text -/

#eval (List.range 0x100).filter fun n => isAsciiControl (Char.ofNat n)
#eval String.ofList ((List.range 0x100).map Char.ofNat |>.filter isAsciiPunctuation)
#eval String.ofList ((List.range 0x100).map Char.ofNat |>.filter isCharacterReferenceChar)

#eval ["", "plain", "a\\*b\\_c", "\\\\", "\\a", "trailing\\", "\\é", "&amp;", "&amp", "&copy; &COPY;",
  "&CounterClockwiseContourIntegral;", "&CounterClockwiseContourIntegralX;", "&ngE; &nbsp;",
  "&#35; &#x22; &#X22; &#0; &#xD800; &#1234567; &#12345678; &#x10FFFF; &#x110000;",
  "&#x0000041; &#000065; &#0000065; &#00000065;", "&#; &#x; &#xg; &#12a; &foo; &; &&amp;",
  "é&eacute;→&rarr;", "&a b;", "\\&amp;"].map decodeText

/-- `characterReference? body`, with `body` a subslice of a slice that starts after its string's
start. -/
def charRef (body : String) : Option String :=
  let s := ("ab&" ++ body ++ ";").toSlice.drop 2
  characterReference? (s.subslice! (s.pos! ⟨1⟩) (s.pos! ⟨1 + body.utf8ByteSize⟩))

#eval ["amp", "#35", "#x22", "#X22", "#0", "#xD800", "#1234567", "#12345678", "#x10FFFF",
  "#x110000", "#x0000041", "#0000065", "#00000065", "#", "#x", "#X", "foo", "",
  "CounterClockwiseContourIntegral", "CounterClockwiseContourIntegralX", "ééé"].map charRef

/-- `decodeCharacterReference?` at byte `i` of `t`, in a slice that starts after its string's
start: the decoded text and the offset after the `;`. -/
def decodeRef (t : String) (i : Nat) : Option (String × Nat) :=
  let s := ("xyz" ++ t).toSlice.drop 3
  (decodeCharacterReference? (s.pos! ⟨i⟩)).map fun (v, p) => (v, p.offset.byteIdx)

#eval decodeRef "&amp;rest" 1
#eval decodeRef "&amp" 1
#eval decodeRef "a&#x41;b" 2
#eval decodeRef "&;" 1
#eval decodeRef "&a b;" 1
#eval decodeRef "&é;" 1
#eval decodeRef ("&" ++ "".pushn 'a' 31 ++ ";") 1
#eval decodeRef ("&" ++ "".pushn 'a' 32 ++ ";") 1

/-! ## Lines -/

/-- A subslice as its offsets and its text. -/
def showSub {s : String.Slice} (sl : s.Subslice) : Nat × Nat × String :=
  (sl.startInclusive.offset.byteIdx, sl.endExclusive.offset.byteIdx, sl.copy)

/-- The valid positions of `s`, in order. -/
def positions (s : String.Slice) : List s.Pos := Id.run do
  let mut out := []
  let mut p := s.startPos
  while h : p ≠ s.endPos do
    out := p :: out
    p := p.next h
  return (p :: out).reverse

/-- Text with every kind of line ending, multi-byte characters and trailing whitespace. -/
def src : String := "ab é \r\ncd\t →\n\n  ef \r  gh\r\n"

/-- `src` as a slice that starts after its string's start. -/
def sl : String.Slice := ("<<" ++ src).toSlice.drop 2

/-- The position of `sl` at byte `n`. -/
def P (n : Nat) : sl.Pos := sl.pos! ⟨n⟩

#eval sl.copy
#eval (positions sl).map (·.offset.byteIdx)
#eval showSub (subsliceClamped (P 1) (P 5))
#eval showSub (subsliceClamped (P 5) (P 1))
#eval (positions sl).map fun p =>
  (p.offset.byteIdx, (parseLineEnding? sl.toSubslice p).map (·.offset.byteIdx))
-- An input that ends between a `\r` and its `\n`, and one that ends at the `\r`.
#eval (parseLineEnding? (sl.subslice! (P 0) (P 7)) (P 6)).map (·.offset.byteIdx)
#eval (parseLineEnding? (sl.subslice! (P 0) (P 6)) (P 6)).map (·.offset.byteIdx)

#eval showSub (trimTrailing sl.toSubslice Char.isWhitespace)
#eval showSub (trimTrailing (sl.subslice! (P 0) (P 8)) Char.isWhitespace)
#eval showSub (trimTrailing (sl.subslice! (P 7) (P 15)) (fun c => c == '→' || c == ' '))
#eval showSub (trimTrailing (sl.subslice! (P 3) (P 3)) (fun _ => true))
#eval showSub (trimTrailing (sl.subslice! (P 2) (P 15)) (fun _ => true))
#eval showSub (trimTrailing (sl.subslice! (P 2) (P 15)) (fun _ => false))

/-- Three lines of `sl`, the last one empty. -/
def three : Lines sl :=
  ((Lines.singleton (sl.subslice! (P 0) (P 6))).push (sl.subslice! (P 8) (P 15))).push
    (sl.subslice! (P 16) (P 16))

#eval three.toArray.map showSub
#eval (showSub three.first, showSub three.last, showSub three.extent)
#eval three.copy
#eval (three.text, three.text " ¶ ", (Lines.singleton (sl.subslice! (P 0) (P 2))).text)
#eval showSub (span (sl.subslice! (P 8) (P 15)) (sl.subslice! (P 0) (P 6)))
#eval showSub (span (sl.subslice! (P 0) (P 2)) (sl.subslice! (P 8) (P 15)))
#eval (default : Lines sl).toArray.map showSub

/-! ## Inline sources -/

/-- The lines of `s` without their line endings (`\n`, `\r\n` or `\r`), as a block parser carves a
paragraph. -/
def splitLines (s : String.Slice) : Lines s := Id.run do
  let mut out : Array s.Subslice := #[]
  let mut start := s.startPos
  let mut p := s.startPos
  while h : p ≠ s.endPos do
    match parseLineEnding? s.toSubslice p with
    | some q =>
      out := out.push (subsliceClamped start p)
      start := q
      p := q
    | none => p := p.next h
  out := out.push (subsliceClamped start s.endPos)
  return (out.extract 1 out.size).foldl Lines.push (Lines.singleton out[0]!)

/-- A paragraph with leading spaces and tabs, every kind of line ending, multi-byte characters
and trailing whitespace. -/
def para : String := "  first é line  \r\n\tsecond\t\nthird →  \r   last \t "

/-- `para` as a slice that starts after its string's start. -/
def ps : String.Slice := ("> " ++ para).toSlice.drop 2

def paraLines : Lines ps := splitLines ps

def isrc : InlineSource ps := InlineSource.ofLines paraLines

#eval paraLines.toArray.map showSub
#eval isrc.lines.map showSub
#eval (isrc.startPos.offset.byteIdx, isrc.stopPos.offset.byteIdx)
#eval (positions ps).map fun p => (p.offset.byteIdx, isrc.lineIndex p)

/-- Every third position of `ps`, and its end. -/
def sample : List ps.Pos :=
  ((positions ps).zipIdx.filter (·.2 % 3 == 0)).map (·.1) ++ [ps.endPos]

#eval sample.map fun p1 => sample.map fun p2 =>
  (p1.offset.byteIdx, p2.offset.byteIdx, (isrc.linesBetween p1 p2).toArray.map showSub)

#eval (InlineSource.ofLines (Lines.singleton (ps.subslice! ps.startPos ps.startPos))).lines.map showSub
#eval (InlineSource.ofLines (Lines.singleton ps.toSubslice)).lines.map showSub
#eval (default : InlineSource ps).lines.map showSub
#eval (default : InlineSource "".toSlice).lines.map showSub
