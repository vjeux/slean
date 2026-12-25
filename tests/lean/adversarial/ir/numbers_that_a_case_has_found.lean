/-!
What an alternative of a `case` reads of the value that the `case` is on (spec 046 FR16): the number that it's for, which a program's code
knows without making it. Each kind of comparison, whose answer is returned, kept in a pair, turned round or asked a second time; answers that
come by a parameter or a join point, or from two places; loops that end on one. The numbers are on both sides of 2^31, 2^32, 2^62, 2^63 and
2^64, so that each comparison takes its short way and the runtime's. Run by `lean`, and as a program.
-/

@[noinline] def same (a b : Nat) : Bool := let c := a == b; match c with | true => c | false => c
@[noinline] def turned (a b : Nat) : Bool × Nat := let c := a.ble b; if c then (c, a) else (!c, b)
@[noinline] def words (a b : UInt64) : Bool × UInt64 := let c := a == b; if c then (c, a) else (c, b)
@[noinline] def bytes (a b : UInt8) : Bool × UInt64 := let c := decide (a < b); if c then (c, c.toUInt64 + 7) else (c, c.toUInt64)
@[noinline] def floats (a b : Float) : Bool × Bool := let c := decide (a < b); if c then (c, !c) else (c, c)
@[noinline] def strings (a b : String) : Bool × String := let c := a == b; if c then (c, a) else (c, b)
@[noinline] def ints (a b : Int) : Bool × Int := let c := a == b; if c then (c, a) else (c, b)
@[noinline] def intsBelow (a b : Int) : Bool × Bool := let c := decide (a < b); if c then (c, true) else (false, c)
@[noinline] def given (c : Bool) (a b : Nat) : Bool × Nat := if c then (c, a) else (c, b)
@[noinline] def joined (a b c : Nat) : Bool × Nat := let d := if a < b then b == c else a == c; if d then (d, a) else (d, b)
@[noinline] def three (a b : Nat) : Bool × Bool × Nat :=
  let c := a == b; let d := decide (a ≤ b); if c then (c, d, 1) else if d then (c, d, 2) else (c, d, 3)
@[noinline] def nested (a b : Nat) : List Bool :=
  let c := decide (a < b); if c then (if a == 0 then [c, c] else if c then [c] else [!c, c]) else if c then [] else [c, !c, c]
/-- An enumeration's number, in each of its alternatives, and in one for the rest. -/
@[noinline] def order (o : Ordering) : List Ordering := match o with | .lt => [o, .gt] | .eq => [.lt, o] | .gt => [o, o, .eq]
@[noinline] def orderOrRest (o : Ordering) : List Ordering := match o with | .eq => [o] | r => [r, o]

def place (o : Ordering) : Nat := match o with | .lt => 0 | .eq => 1 | .gt => 2

@[noinline] def has (xs : Array Nat) (x : Nat) : Bool := xs.contains x
@[noinline] def hasChar (xs : Array Char) (x : Char) : Bool := xs.contains x
@[noinline] def hasByte (xs : ByteArray) (x : UInt8) : Bool := xs.data.contains x
@[noinline] def anyAbove (xs : Array Nat) (x : Nat) : Bool := xs.any (x < ·)
@[noinline] def allAbove (xs : Array Nat) (x : Nat) : Bool := xs.all (x < ·)
@[noinline] def equal (xs ys : Array Nat) : Bool := xs == ys
@[noinline] def equalWords (xs ys : Array UInt64) : Bool := xs == ys
@[noinline] def equalLists (xs ys : List Nat) : Bool := xs == ys
/-- The first place, and whether there is one: the loop's end is asked behind it. -/
@[noinline] def first (xs : Array Nat) (x : Nat) : Nat × Bool := Id.run do
  let mut at' := 0; let mut found := false
  for y in xs do
    found := y == x
    if found then break
    at' := at' + 1
  return (at', found)

def numbers : List Nat :=
  [0, 1, 2, 255, 256, 2 ^ 31 - 1, 2 ^ 31, 2 ^ 32 - 1, 2 ^ 32, 2 ^ 62 - 1, 2 ^ 62, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 63 + 1, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 64 + 1,
   10 ^ 30, 10 ^ 30 + 1]

def main : IO Unit := do
  for a in numbers do
    let mut h : UInt64 := 7
    for b in numbers do
      let said := [toString (same a b), toString (turned a b), toString (words a.toUInt64 b.toUInt64), toString (bytes a.toUInt8 b.toUInt8),
        toString (floats a.toFloat b.toFloat), toString (strings (toString a) (toString b)), toString (ints a b), toString (ints (-a) b),
        toString (intsBelow a (-b)), toString (intsBelow (-a) (-b)), toString (given (a < b) a b), toString (three a b), toString (nested a b),
        toString (numbers.map fun c => joined a b c), toString ((order (compare a b)).map place),
        toString ((orderOrRest (compare a b)).map place)]
      h := said.foldl (fun h s => mixHash h (hash s)) h
    IO.println s!"{a}: {h} {same a a} {turned a (a + 1)} {ints a (a + 1)} {three a a} {nested a (a + 1)} {nested (a + 1) a}"
  for n in [0, 1, 2, 3, 7, 8, 9, 100] do
    let xs := (Array.range n).map (· * 3); let ys := xs.push (2 ^ 64); let cs := (Array.range n).map fun i => Char.ofNat (97 + i)
    let ws := xs.map (·.toUInt64)
    for x in [0, 1, 3, 6, 21, 24, 297, 2 ^ 64, 2 ^ 64 + 1] do
      let other := xs.map fun y => if y == x then y + 1 else y
      IO.println s!"{n} {x}: {has xs x} {has ys x} {hasChar cs (Char.ofNat (97 + x % 200))} {hasByte ⟨xs.map (·.toUInt8)⟩ x.toUInt8} {anyAbove xs x} \
        {anyAbove ys x} {allAbove xs x} {allAbove ys x} {equal xs other} {equal ys ys} {equal ys (xs.push (2 ^ 64))} {equalWords ws ws} \
        {equalWords ws (other.map (·.toUInt64))} {equalLists xs.toList other.toList} {equalLists ys.toList (xs.push (2 ^ 64)).toList} {first ys x}"

#eval main
