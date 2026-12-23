-- spec 015 FR66, FR67: natural number subtractions, whose 0 compiled code moves as an immediate,
-- and string positions' end tests, which it runs as one comparison: positions before, at and past
-- a string's end (ASCII and multi-byte), positions past the small numbers, and differences that
-- saturate at 0, of small and big numbers.
@[noinline] def atEnd (s : String) (p : Nat) : Bool := String.Pos.Raw.atEnd s ⟨p⟩
@[noinline] def sub (a b : Nat) : Nat := a - b

def main : IO Unit := do
  for s in ["", "a", "abc", "héllo", "日本"] do
    IO.println s!"{s.utf8ByteSize}: {(List.range (s.utf8ByteSize + 3)).map (atEnd s)}"
  let big : List Nat := [2^62, 2^63 - 1, 2^63, 2^63 + 1, 2^64, 2^100]
  IO.println s!"{big.map (atEnd "abc")} {big.map (atEnd "")}"
  let ns : List Nat := [0, 1, 2, 5, 2^63 - 1, 2^63, 2^64 + 7]
  for a in ns do
    IO.println s!"{a}: {ns.map (sub a)}"

#eval main
