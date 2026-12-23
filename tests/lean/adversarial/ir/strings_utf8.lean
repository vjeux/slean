/-!
Adversarial IR test (spec 006 FR16, spec 015 FR51): strings, characters and byte arrays. Positions are
byte offsets into UTF-8, so every operation is tried on strings of 1-, 2-, 3- and 4-byte
characters, at the start, the end, past the end and in the middle of a character; compiled code
reads and pushes characters in place. Slices, splits, searches, replacements, conversions and
comparisons all print what they give; invalid UTF-8 is refused.
-/

def strings : List String :=
  ["", "a", "abc", "é", "aé", "éa", "日本語", "𝔸𝔹", "x𝔸y", "\x00", "a\x00b", "\u200b", "e\u0301", "ß", "aAbB", "  pad  ", "a,b,,c,", "line1\nline2\r\n", "🎉🎊"]

/-! Positions: iterate by position and read at every byte offset. -/

@[noinline] def byPos (s : String) : List (Nat × Char) := Id.run do
  let mut p := s.startPos
  let mut out := []
  let mut fuel := s.length
  while fuel > 0 do
    if h : p ≠ s.endPos then
      out := (p.offset.byteIdx, p.get h) :: out
      p := p.next h
    fuel := fuel - 1
  return out.reverse
@[noinline] def rawReads (s : String) : List Char := (List.range (s.utf8ByteSize + 2)).map fun i => String.Pos.Raw.get s ⟨i⟩
@[noinline] def validity (s : String) : List Bool := (List.range (s.utf8ByteSize + 2)).map fun i => String.Pos.Raw.isValid s ⟨i⟩

/-! Building in place: push, append, map, filter, reverse, and conversions both ways. -/

@[noinline] def build (s : String) (n : Nat) : String × String × Nat := Id.run do
  let mut t := s
  let mut u := ""
  for i in [0:n] do
    t := t.push (Char.ofNat (0x100 * i + 0x41))
    if i % 2 == 0 then u := u ++ t else u := t ++ u
  return (t, u, t.utf8ByteSize + u.length)
@[noinline] def caesar (s : String) (k : Nat) : String := s.map fun c => if c.isAlpha then Char.ofNat (c.toNat + k) else c
@[noinline] def wordsOf (s : String) : List String := s.splitToList (fun c => c == ' ' || c == ',')

/-! Characters. -/

@[noinline] def charInfo (c : Char) : String :=
  s!"{c.toNat} {c.isWhitespace} {c.isUpper} {c.isLower} {c.isAlpha} {c.isDigit} {c.isAlphanum} {c.toUpper} {c.toLower} {c.utf8Size} {c.quote}"
@[noinline] def fromNats : List Char := [0, 65, 0xD7FF, 0xD800, 0xDFFF, 0xE000, 0x10FFFF, 0x110000, 2^32 + 65].map Char.ofNat

/-! Bytes. -/

@[noinline] def decode (bs : List UInt8) : String := match String.fromUTF8? ⟨bs.toArray⟩ with | some s => s!"{s.length} {s.quote}" | none => "invalid"
@[noinline] def byteOps (b : ByteArray) : String :=
  let c := b.push 200
  let d := (List.range 3).foldl (fun d i => if i < d.size then d.set! i (d.get! i + 1) else d) c
  let e := d.copySlice 0 b 1 2
  s!"{b.toList} {c.toList} {d.toList} {e.toList} {(b ++ c).size} {(d.extract 1 3).toList} {b == b.push 0 |>.not} {hash b == hash (c.extract 0 b.size)} {le b}"
where
  le (b : ByteArray) : UInt64 := (List.range 8).foldl (fun x i => if i < b.size then x ||| (b.get! i).toUInt64 <<< (8 * i).toUInt64 else x) 0

def main : IO Unit := do
  for s in strings do
    IO.println s!"{s.quote} {s.length} {s.utf8ByteSize} {byPos s} {rawReads s} {validity s} {s.toUTF8.toList}"
    IO.println s!"  {s.toList} {(String.ofList s.toList) == s} {s.toList.reverse} {s.toUpper} {s.toLower} {s.capitalize} {s.isEmpty} {s.hash}"
    IO.println s!"  {s.trimAscii.toString} {s.splitOn ","} {s.splitOn "a"} {s.splitOn "\n"} {s.replace "a" "éé"} {s.replace "" "-"} {(s.take 2).toString} {(s.drop 1).toString} {(s.takeEnd 1).toString}"
    IO.println s!"  {s.startsWith "a"} {s.endsWith "b"} {s.contains 'é'} {s.any (·.isUpper)} {s.all (· != ' ')} {(s.find? 'a').isSome} {s.front} {s.back} {s.intercalate ["1", "2", "3"]}"
  for a in strings do
    IO.println s!"{strings.map fun b => (decide (a < b), a == b, compare a b == .gt, a.isPrefixOf b)}"
  IO.println s!"{build "" 0} {build "é" 5} {(build "" 300).2.2} {caesar "aZé 9" 1} {wordsOf "a b,,c  d"} {wordsOf ""}"
  for c in ['a', 'Z', '9', ' ', '\n', 'é', 'İ', '𝔸', '\x00', '\x7f'] do IO.println (charInfo c)
  IO.println s!"{fromNats.map Char.toNat} {"𝔸é".toList.map Char.toNat} {"abc".toNat?} {"0123".toNat?} {"12_3".toNat?} {"-5".toInt?} {"".toNat?} {"99999999999999999999999".toNat?}"
  for bs in [[], [0x61], [0xC3, 0xA9], [0xC3], [0xA9], [0xED, 0xA0, 0x80], [0xF0, 0x9D, 0x94, 0xB8], [0xF4, 0x90, 0x80, 0x80], [0xC0, 0x80], [0xE2, 0x82], [0, 0]] do IO.println (decode bs)
  IO.println s!"{byteOps ⟨#[1, 2, 3, 4]⟩} {byteOps ⟨#[]⟩} {byteOps ⟨#[255]⟩}"
  IO.println s!"{"a".append "b"} {"abc" ++ "" ++ "é"} {String.join ["x", "", "yz"]} {", ".intercalate []} {"".pushn 'é' 3} {String.singleton '𝔸'} {repr "tab\t\"q\" \\ é"}"

#eval main
