-- min-lean: 4.34.0 (stock Lean v4.33.1 ends with a segmentation fault)
/-!
Every function on a string's or a slice's positions, at every position there is and at those there are
not (spec 002 FR29, FR35): strings and inner slices with characters of one to four bytes, positions
inside a character, past the end and too big for a machine word.
-/

def strs : List String := ["", "a", "ab", "é", "aé", "éa", "€", "a€b", "𝔸", "x𝔸y", "héllo wörld", "日本語", "a\u0000b", "\u007f\u0080", "\u07ff\u0800",
  "\uffff" ++ toString (Char.ofNat 0x10000), toString (Char.ofNat 0x10ffff), " \t x\r\n ", "   ", "12_3", "_1", "1_", "007", "٣", "e\u0301", String.ofList (List.replicate 40 'é')]
def bigs : List Nat := [2 ^ 31, 2 ^ 32, 2 ^ 62, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 65]

@[noinline] def sliceOf (s : String) (a b : Nat) : Option String.Slice := do s.slice? (← s.pos? ⟨a⟩) (← s.pos? ⟨b⟩)
/-- The slices of `s`; of a long one, those near its ends. -/
def slices (s : String) : List String.Slice := Id.run do
  let n := s.utf8ByteSize
  let mut r := []
  for a in [0:n + 1] do for b in [a:n + 1] do
    if n > 14 && !(a < 4 && b + 4 > n) then continue
    if let some x := sliceOf s a b then r := x :: r
  return r.reverse
def bounds (s : String.Slice) : String := s!"[{s.startInclusive.offset.byteIdx},{s.endExclusive.offset.byteIdx})"
def offs {s : String.Slice} : Option s.Pos → String | none => "-" | some p => toString p.offset.byteIdx
def code : Option Char → String | none => "-" | some c => toString c.toNat

def rawPositions : IO Unit := do
  for s in strs do
    IO.println s!"{repr s} {s.length}"
    for i in List.range (s.utf8ByteSize + 3) ++ bigs do
      let p : String.Pos.Raw := ⟨i⟩
      IO.println s!"  {i}: {(p.get s).toNat} {code (p.get? s)} next {(p.next s).byteIdx} prev {(p.prev s).byteIdx} {p.atEnd s} {p.isValid s} set {repr (p.set s 'x')} {repr (p.set s '€')} {(p.set s 'ü').length} extract {repr (p.extract s s.rawEndPos)} {repr (String.Pos.Raw.extract s ⟨1⟩ p)}"
def slicePositions : IO Unit := do
  for s in strs do for t in slices s do
    IO.println s!"{repr s} {bounds t} {t.isNat} trimmed {bounds t.trimAscii} {bounds t.trimAsciiStart} {bounds t.trimAsciiEnd}"
    let offsets := List.range (t.utf8ByteSize + 2) ++ bigs
    IO.println s!"  valid: {offsets.map fun i => ((String.Pos.Raw.mk i).isValidForSlice t, offs (t.pos? ⟨i⟩))}"
    for p in offsets.filterMap fun i => t.pos? ⟨i⟩ do
      let mut l := s!"  {p.offset.byteIdx}: {code p.get?} next {offs p.next?} prev {offs p.prev?}"
      if p != t.endPos then l := l ++ s!" get! {p.get!.toNat} next! {p.next!.offset.byteIdx}"
      if h : p ≠ t.endPos then l := l ++ s!" get {(p.get h).toNat} next {(p.next h).offset.byteIdx}"
      for n in [0, 1, 2, 5, 2 ^ 64 + 1] do l := l ++ s!" {(p.nextn n).offset.byteIdx}/{(p.prevn n).offset.byteIdx}"
      IO.println l
/-- `String.map` and `set` in a loop: characters of every width in the place of others. -/
def changed : IO Unit := do
  for s in strs do
    let kept := s ++ "!"
    IO.println s!"{repr (s.map Char.toUpper)} {repr (s.map fun c => if c.isAlpha then 'ß' else 'b')} {repr (kept.map fun c => if c == '!' then '𝔸' else c)} {repr kept}"
def main : IO Unit := do rawPositions; slicePositions; changed
#eval main
