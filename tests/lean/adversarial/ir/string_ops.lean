-- spec 015 FR51: the strings' accessors and ASCII fast paths, which compiled code runs inline:
-- lengths, characters and bytes of ASCII strings and of strings with two-, three- and four-byte
-- characters, the end of a string, and equality (one object, equal bytes, other bytes, other sizes).
@[noinline] def lens (s : String) : Nat × Nat := (s.length, s.utf8ByteSize)

@[noinline] def chars (s : String) : List Char := Id.run do
  let mut out := []
  let mut p : String.Pos.Raw := ⟨0⟩
  for _ in [0:s.utf8ByteSize] do
    if h : p.atEnd s then
      break
    else
      out := p.get' s h :: out
      p := p.next' s h
  return out.reverse

@[noinline] def bytes (s : String) : List UInt8 := Id.run do
  let mut out := []
  for i in [0:s.utf8ByteSize] do
    if h : (⟨i⟩ : String.Pos.Raw) < s.rawEndPos then
      out := s.getUTF8Byte ⟨i⟩ h :: out
  return out.reverse

@[noinline] def same (a b : String) : Bool := a == b

def main : IO Unit := do
  for s in ["", "hello", "héllo wörld", "∀x, x ≤ 😀!", "a"] do
    IO.println s!"{repr s}: {lens s} {chars s} {bytes s}"
  let a := "abc"
  let b := "ab" ++ "c"
  IO.println [same a a, same a b, same a "abd", same a "ab", same "" "", same "é" "e"]

#eval main
