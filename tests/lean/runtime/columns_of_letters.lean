import Lean
/-!
spec 006 FR18, spec 002 FR35: the columns an editor counts, UTF-16 units, and the ones Lean counts, letters, by every
function of Lean's that goes from one to the other, over texts with letters of one to four bytes and line breaks: at
every byte, inside a letter and past the end too, and at columns past the end of a line.
-/

open Lean

/-- A generator of numbers (xorshift). -/
def next (x : UInt64) : UInt64 :=
  let x := x ^^^ (x <<< 13)
  let x := x ^^^ (x >>> 7)
  x ^^^ (x <<< 17)

/-- A text of `n` letters of all four lengths, and line breaks. -/
def text (seed : UInt64) (n : Nat) : String × UInt64 := Id.run do
  let mut x := seed
  let mut s := ""
  for _ in [0:n] do
    x := next x
    let r := (x >>> 8).toNat
    s := s.push <| match (x % 6).toNat with
      | 0 => '\n'
      | 1 => Char.ofNat (0x20 + r % 0x5f)
      | 2 => Char.ofNat (0x80 + r % 0x780)
      | 3 => Char.ofNat (0x800 + r % 0xd000)
      | _ => Char.ofNat (0x10000 + r % 0x100000)
  return (s, x)

/-- What every function says of the text `s`, as one number. -/
def say (s : String) : UInt64 := Id.run do
  let m := FileMap.ofString s
  let mut h : UInt64 := hash s.utf16Length
  let mix (h : UInt64) (n : Nat) : UInt64 := mixHash h (hash n)
  for b in [0:s.utf8ByteSize + 3] do
    let p : String.Pos.Raw := ⟨b⟩
    let q := m.toPosition p
    let l := m.utf8PosToLspPos p
    h := mix (mix (mix (mix h q.line) q.column) l.line) l.character
    h := mix (mix h (m.ofPosition q).byteIdx) (m.lspPosToUtf8Pos l).byteIdx
    let l' := m.leanPosToLspPos q
    h := mix (mix h l'.line) l'.character
  for c in [0:s.length + 3] do
    h := mix h (s.codepointPosToUtf16Pos c)
    h := mix h (s.codepointPosToUtf8PosFrom 0 c).byteIdx
    h := mix h (s.utf16PosToCodepointPos c)
    for line in [0, 1, 2, m.positions.size] do
      h := mix h (m.lspPosToUtf8Pos ⟨line, c⟩).byteIdx
      h := mix h (m.ofPosition ⟨line, c⟩).byteIdx
  return h

#eval show IO Unit from do
  let mut x : UInt64 := 88172645463325252
  for i in [0:60] do
    let (s, x') := text x (i * 2)
    x := x'
    IO.println s!"{s.length} {s.utf8ByteSize} {s.utf16Length} {say s}"
