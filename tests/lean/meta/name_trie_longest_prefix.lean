import Lean
open Lean

/-! spec 001 FR1: `NameTrie.findLongestPrefix?` against Lean, now that slean reads the key's
parts from the name's own nodes instead of building `toKey`'s list of `NamePart`s: string and
numeric parts (numbers order before strings), the deepest value on the path once the key runs
out, only the node's own value when a child is missing, private names and the anonymous root. -/

def t : NameTrie Nat :=
  NameTrie.empty
    |>.insert `a 1
    |>.insert `a.b.c 3
    |>.insert (Name.mkNum `a 7) 7
    |>.insert (Name.mkNum (Name.mkNum `a 7) 2) 72
    |>.insert `x.y 9
    |>.insert (Name.mkStr (Name.mkNum `_private.M 0) "f") 5

def probe (t : NameTrie Nat) (n : Name) : String := s!"{n}: {t.findLongestPrefix? n}"

#eval do
  for n in [`a, `a.b, `a.b.c, `a.b.c.d, `a.b.d, Name.mkNum `a 7, Name.mkNum (Name.mkNum `a 7) 2,
      Name.mkNum (Name.mkNum `a 7) 3, Name.mkNum `a 8, `a.z, `x, `x.y.z, `x.z, `q, .anonymous,
      Name.mkStr (Name.mkStr (Name.mkNum `_private.M 0) "f") "g",
      Name.mkStr (Name.mkNum `_private.M 1) "f", Name.mkNum `x 1, Name.mkNum .anonymous 4] do
    IO.println (probe t n)

def t0 : NameTrie Nat := NameTrie.empty |>.insert .anonymous 0 |>.insert `p.q 2

#eval do
  for n in [`p, `p.q, `p.q.r, `z, .anonymous, Name.mkNum `p 1] do
    IO.println (probe t0 n)
