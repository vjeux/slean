-- min-lean: 4.34.0 (stock Lean v4.33.1 ends with a segmentation fault)
/-!
Adversarial IR test (spec 006 FR16, spec 015 FR51, spec 010): the boundary values of the string operations.
Every operation runs over strings of every width of character, NUL and the last code point of each width
among them, at every position: below and past the end, inside a character, and too big for a machine word.
Decoding runs over each malformed sequence of UTF-8. One line per operation and string.
-/

def big : List Nat := [2^31 - 1, 2^31, 2^32 - 1, 2^32, 2^62, 2^63 - 1, 2^63, 2^64 - 1, 2^64, 2^64 + 1, 2^70]

def strs : List String := [
  "", "a", "é", "€", "😀", "\x00", "a\x00b", "aé€😀b", "😀😀", "éa", "\r\n", "\u007f\u0080", "\u07ff\u0800",
  "\ud7ff\ue000", "\uffff", String.ofList [Char.ofNat 0x10000, Char.ofNat 0x10ffff], "ab ab", "  é x  ",
  "abcdefgh", "abcdefg\u00e9", "日本語", String.ofList (List.replicate 40 'x'), String.ofList (List.replicate 13 'é' ++ ['z'])]

def quote (s : String) : String := s!"{s.toList.map Char.toNat}"

def poss (s : String) : List Nat := List.range (s.utf8ByteSize + 3) ++ big

def line (what : String) (s : String) (rs : List String) : IO Unit :=
  IO.println s!"{what} {quote s}: {rs.length} {(", ".intercalate rs).hash} {(", ".intercalate rs).take 300}"

def onPositions (what : String) (f : String → String.Pos.Raw → String) : IO Unit := do
  for s in strs do line what s ((poss s).map fun i => f s ⟨i⟩)

def onPairs (what : String) (f : String → String → String) : IO Unit := do
  for s in strs do line what s (strs.map (f s))

def chars : List Char := ['a', '\x00', '\x7f', '\u0080', 'é', '\u07ff', '\u0800', '\ud7ff', '\ue000', '\uffff', Char.ofNat 0x10000, Char.ofNat 0x10ffff]

def byteStrs : List (List UInt8) := [
  [], [0x61], [0x80], [0xbf], [0xc0, 0x80], [0xc1, 0xbf], [0xc2, 0x80], [0xc2], [0xc2, 0x41], [0xdf, 0xbf],
  [0xe0, 0x9f, 0xbf], [0xe0, 0xa0, 0x80], [0xe0, 0xa0], [0xed, 0x9f, 0xbf], [0xed, 0xa0, 0x80], [0xed, 0xbf, 0xbf],
  [0xee, 0x80, 0x80], [0xef, 0xbf, 0xbf], [0xf0, 0x8f, 0xbf, 0xbf], [0xf0, 0x90, 0x80, 0x80], [0xf0, 0x90, 0x80],
  [0xf4, 0x8f, 0xbf, 0xbf], [0xf4, 0x90, 0x80, 0x80], [0xf5, 0x80, 0x80, 0x80], [0xf8, 0x88, 0x80, 0x80, 0x80],
  [0xff], [0xfe], [0x61, 0xff, 0x62], [0x61, 0, 0x62], [0xc3, 0xa9, 0x80], [0xe2, 0x82, 0xac, 0xe2, 0x82]]

def main : IO Unit := do
  onPositions "get" fun s i => s!"{(i.get s).toNat}"
  onPositions "get?" fun s i => s!"{(i.get? s).map Char.toNat}"
  onPositions "next" fun s i => s!"{(i.next s).byteIdx}"
  onPositions "prev" fun s i => s!"{(i.prev s).byteIdx}"
  onPositions "atEnd" fun s i => s!"{i.atEnd s}"
  onPositions "isValid" fun s i => s!"{i.isValid s}"
  onPositions "hasPrefixAt" fun s i => s!"{(i.extract s ⟨i.byteIdx + 2⟩).length}"
  for c in chars do
    onPositions s!"set {c.toNat}" fun s i => quote (i.set s c)
    onPositions s!"modify {c.toNat}" fun s i => quote (i.modify s fun _ => c)
  for s in strs do
    for j in poss s do
      line s!"extract to {j}" s ((poss s).map fun i => quote (String.Pos.Raw.extract s ⟨i⟩ ⟨j⟩))
  onPairs "append" fun s t => quote (s ++ t)
  onPairs "==" fun s t => s!"{s == t} {decide (s = t)}"
  onPairs "<" fun s t => s!"{decide (s < t)} {decide (s ≤ t)} {repr (compare s t)}"
  onPairs "isPrefixOf" fun s t => s!"{s.isPrefixOf t} {t.startsWith s} {t.endsWith s} {t.contains s}"
  onPairs "splitOn" fun s t => s!"{(t.splitOn s).map quote}"
  onPairs "replace" fun s t => quote (t.replace s "é€")
  onPairs "find" fun s t => s!"{(t.find? s).map (·.offset.byteIdx)}"
  for s in strs do
    line "whole" s [s!"{s.length}", s!"{s.utf8ByteSize}", s!"{s.hash}", s!"{s.isEmpty}", s!"{s.toUTF8}", quote s.toUpper,
      quote s.toLower, quote s.capitalize, quote s.trimAscii.toString, s!"{s.toNat?}", s!"{s.toInt?}", s!"{s.isNat}", s!"{s.quote}",
      s!"{repr s}", quote (s.push '€'), quote (s.pushn 'é' 3), quote (s.dropEnd 1).toString, quote (s.drop 2).toString,
      quote (s.takeWhile Char.isAlpha).toString, quote (String.ofList s.toList.reverse), s!"{s.any (· == 'b')}", s!"{s.lines.toList.map (·.copy)}",
      quote (String.singleton (s.front)), quote (String.singleton s.back), s!"{s.toName}", s!"{s.crlfToLf.length}"]
    line "getUtf8Byte" s ((List.range s.utf8ByteSize).map fun i => if h : i < s.utf8ByteSize then s!"{s.getUTF8Byte ⟨i⟩ h}" else "")
  for b in byteStrs do
    let a : ByteArray := ⟨b.toArray⟩
    IO.println s!"bytes {b}: {a.validateUTF8} {(String.fromUTF8? a).map quote} {a.hash}"
  for n in big ++ [0, 9, 10, 99, 100, 2^63 + 5, 10^19, 10^20, 10^100] do
    IO.println s!"nat {n}: {n.repr} {toString n} {n.toDigits 16} {n.toSuperscriptString} {(toString n).toNat?} {(USize.ofNat n)} {(USize.ofNat n).repr}"
  for t in ["0", "00", "-0", "-", "+1", "1_000", "_1", "1_", "1__0", " 1", "1 ", "٣", "18446744073709551616", "-9223372036854775809", "0x10", "1e3", ""] do
    IO.println s!"parse {t}: {t.toNat?} {t.toInt?} {t.isNat} {t.isInt}"

#eval main
