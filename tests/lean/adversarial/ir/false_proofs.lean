/-!
Adversarial IR test (spec 040 FR92, spec 047 FR1): values whose types prove something false: a character
past the last code point, structures whose fields are not as their proofs say, a `Vector` of another
length, a word made of a number that does not fit. Compiled code computes with the values.
-/

@[noinline] def mk (x : UInt32) : Char := ⟨x, sorry⟩
@[noinline] def tests (c : Char) : List Bool :=
  [c.isAlpha, c.isDigit, c == 'a', c < 'z', c.val ≤ 0x10ffff, c.val < 0x110000]
@[noinline] def number (c : Char) : Nat := c.toNat
@[noinline] def which (c : Char) : Nat := match c with | 'a' => 1 | 'b' => 2 | '\x00' => 3 | _ => 4

@[noinline] def get (a : Array Nat) (i : Nat) : Nat := a[i]'(sorry)

structure Pair where
  x : Nat
  y : Nat
  less : x < y
  nonzero : y ≠ 0
@[noinline] def pair (x y : Nat) : Pair := ⟨x, y, sorry, sorry⟩
@[noinline] def ofPair (q : Pair) : List Nat :=
  [q.y - q.x, q.x % q.y, q.x / q.y, if q.x < q.y then 1 else 0, q.x - q.y]
@[noinline] def less (x y : Nat) : Bool :=
  if h : x < y then (have : x < y := h; decide (x < y)) else (have : False := sorry; decide (x < y))

@[noinline] def vector (a : Array Nat) : Vector Nat 4 := ⟨a, sorry⟩
@[noinline] def ofVector (n : Nat) (v : Vector Nat 4) (i : Nat) : List Nat := [v.size, v.toArray.size, v.getD i 7, n]
@[noinline] def word (x : Nat) : USize := USize.ofNatLT (x % 2 ^ 64) sorry
@[noinline] def byte (x : Nat) : UInt8 := UInt8.ofNatLT x sorry

def rows (k : Nat) : List String := Id.run do
  let mut out := []
  for c in [0, 97, 0x10ffff, 0x110000, 0x110061, 0xffffffff] do
    out := out ++ [s!"{c} {tests (mk c)} {number (mk c)} {which (mk c)}"]
  for (x, y) in [(1, 2), (2, 1), (0, 0), (2 ^ 70, 3), (3, 2 ^ 70), (2 ^ 70, 2 ^ 64)] do
    out := out ++ [s!"{x} {y} {ofPair (pair (x + k) (y + k))} {less x y}"]
  for (a, i) in [(#[1, 2], 1), (#[1, 2], 3), (#[1, 2, 3, 4, 5, 6], 5)] do
    out := out ++ [s!"{ofVector k (vector a) i}"]
  return out ++ [s!"{get #[1, 2, 3] (k + 1)} {word (2 ^ 64 - 1 + k)} {byte (300 + k)} {byte 255}"]

/-- The last of many rounds: the functions are compiled by then. -/
def main : IO Unit := do
  let mut last := []
  for i in [0:300] do last := rows (i / 299)
  for x in last do IO.println x

#eval! main
