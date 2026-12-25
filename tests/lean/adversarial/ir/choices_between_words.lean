/-!
Adversarial IR test (spec 006 FR16, spec 015 FR111): an `if` between words, which compiled code may compute on both ways and choose from. Each
function is run on words at the edges: ways that compute something or nothing, that both use the condition's words, that differ in one word
or in two, one choice within another, choices whose answer the next one asks, and in a loop. Beside them ways that must not both be taken:
one that divides by what the condition says isn't 0, one that reads an array where the condition says that it may, one that says something,
one that recurses, one that makes an object, and one whose words are counted elsewhere.
-/

@[noinline] def id' (x : α) : α := x

def words : List UInt64 := [0, 1, 2, 7, 63, 64, 0x7fffffff, 0x80000000, 0xffffffff, 0x100000000, 0x7fffffffffffffff, 0x8000000000000000,
  0xfffffffffffffffe, 0xffffffffffffffff, 0x0123456789abcdef]

@[noinline] def least (a b : UInt64) : UInt64 := if a < b then a else b
@[noinline] def apart (a b : UInt64) : UInt64 := if a < b then b - a else a - b
@[noinline] def both (a b : UInt64) : UInt64 := (if a == b then a + 1 else b * 3) ^^^ (if a ≤ b then a else b)
@[noinline] def nested (a b c : UInt64) : UInt64 := if a < b then (if b < c then a + c else b) else (if a < c then c - a else a)
@[noinline] def chained (a b : UInt64) : UInt64 :=
  let m := if a < b then a else b
  let n := if m < 64 then m + 1 else m
  if n == b then 0 else n
@[noinline] def bytes (a b : UInt8) : UInt8 := if a.toUInt32 + b.toUInt32 > 255 then 255 else a + b
@[noinline] def signed (a b : Int32) : Int32 := if a < b then -a else b >>> 1
@[noinline] def crc (x : UInt32) : UInt32 := if x &&& 1 == 1 then (x >>> 1) ^^^ 0xedb88320 else x >>> 1
@[noinline] def flag (a b : UInt64) : Bool := if a < b then a == 0 else b == 0
@[noinline] def nat (a b : Nat) : Nat := if a < b then a + 1 else b
@[noinline] def int (a b : Int) : Int := if a < b then a - b else b - a
@[noinline] def returned (a b : UInt64) : UInt64 := Id.run do
  if a < b then return a + 1
  return b

@[noinline] def bestSum (a : Array Int64) : Int64 := Id.run do
  let mut (best, here) := (0, 0)
  for x in a do
    here := if here + x < 0 then 0 else here + x
    best := if best < here then here else best
  return best

@[noinline] def count (a : Array UInt8) (x : UInt8) : UInt32 := a.foldl (fun n y => if x == y then n + 1 else n) 0

@[noinline] def crcOf (bs : List UInt8) : UInt32 := bs.foldl (fun h b => Id.run do
  let mut h := h ^^^ b.toUInt32
  for _ in [0:8] do h := crc h
  return h) 0xffffffff

/-! Ways that must not both be taken. -/

@[noinline] def divides (a b : UInt64) : UInt64 := if b == 0 then a else a / b
@[noinline] def least' (a b : Int64) : Int64 := if b == -1 then -a else a / b
@[noinline] def reads (a : Array UInt64) (i : USize) : UInt64 := if h : i.toNat < a.size then a[i] else 5
@[noinline] def says (a b : UInt64) : UInt64 := if a < b then dbgTrace "less" fun _ => a else b
partial def down (a b : UInt64) : UInt64 := if a < b then down (a + 1) b else a
@[noinline] def object (a b : UInt64) : Option UInt64 := if a < b then some a else none
@[noinline] def held (l r : List Nat) (b : Bool) : List Nat × List Nat := (if b then l else r, l)
@[noinline] def big (a b : Nat) : Nat := if a < b then b - a else a * b
@[noinline] def text (a b : UInt64) (s t : String) : String := if a < b then s else t
@[noinline] def float (a b : Float) : Float := if a < b then a + 1 else b

def main : IO Unit := do
  let ws := id' words
  for a in ws do
    let mut line := #[]
    for b in ws do
      line := line.push (least a b) |>.push (apart a b) |>.push (both a b) |>.push (chained a b) |>.push (returned a b)
      line := line ++ ws.toArray.map (nested a b)
      line := line.push (divides a b) |>.push (least' a.toInt64 b.toInt64).toUInt64 |>.push (bytes a.toUInt8 b.toUInt8).toUInt64
      line := line.push (signed a.toUInt32.toInt32 b.toUInt32.toInt32).toUInt32.toUInt64 |>.push (if flag a b then 1 else 0)
      line := line.push (nat a.toNat b.toNat).toUInt64 |>.push (int a.toInt64.toInt b.toInt64.toInt).toInt64.toUInt64
      line := line.push (big a.toNat b.toNat).toUInt64 |>.push ((object a b).getD 9) |>.push (reads ws.toArray (a ^^^ b).toUSize)
    IO.println s!"{a}: {line.size} {line.foldl (fun h x => (h ^^^ x) * 0x100000001b3) 0xcbf29ce484222325}"
  IO.println s!"{ws.map fun a => crc a.toUInt32}"
  IO.println s!"{bestSum #[3, -5, 7, 2, -1, 4, -20, 8, 3]} {bestSum #[-1, -2]} {bestSum #[]}"
  let bs := (List.range 1000).map fun i => (i * i * 31 + i).toUInt8
  IO.println s!"{crcOf bs} {(List.range 256).map fun x => count bs.toArray x.toUInt8}"
  IO.println s!"{says 1 2} {says 2 1} {says 3 3}"
  IO.println s!"{down 5 70000} {down 9 3} {held [1] [2] true} {held [1] [2] false} {held [1, 2, 3] [] (id' false)}"
  IO.println s!"{text 1 2 "s" "t"} {text 2 1 "s" "t"} {float 1 2} {float 2 1} {float (0/0) 1} {float 1 (0/0)}"
