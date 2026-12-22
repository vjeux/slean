/-!
Adversarial IR test (spec 006 FR16, spec 015 FR23, spec 047 FR8): arrays of scalars and of scalar
structures. Compiled code may keep such an array's elements unboxed, in one block, and read, write,
swap and push them in place; every operation here must give what boxed elements give: reads past
the end return the default, writes past the end change nothing, an array held elsewhere is copied
before it is written (and the holder's copy never changes), and an array that leaves the function
(into a list, a structure, a closure, a hash, a library function) holds what it held.
-/

structure Px where
  r : UInt8
  g : UInt8
  b : UInt8
  a : UInt16
  deriving Repr, BEq, Inhabited, Hashable
structure V3 where
  x : Float
  y : Float
  z : Float
  deriving Repr, BEq, Inhabited
structure Cell where
  pos : V3
  w : Float32
  n : UInt32
  on : Bool
  deriving Repr, BEq, Inhabited

@[noinline] def mkPx (n : Nat) : Px := ⟨n.toUInt8, (n * 3).toUInt8, 255 - n.toUInt8, (n * 257).toUInt16⟩
@[noinline] def mkCell (n : Nat) : Cell := ⟨⟨n.toFloat, n.toFloat / 4, -n.toFloat⟩, n.toFloat32 / 8, n.toUInt32 * 100, n % 2 == 0⟩

/-! Build, write, swap, pop and read back, one element type after another. -/

@[noinline] def run64 (n : Nat) : Array UInt64 × UInt64 := Id.run do
  let mut a : Array UInt64 := #[]
  for i in [0:n] do a := a.push (i.toUInt64 * 0x100000001b3)
  for i in [0:n + 3] do a := a.setIfInBounds i (a.getD (i + 1) 77 + 1)
  a := a.swapIfInBounds 0 (n - 1)
  a := a.swapIfInBounds 1 n
  let mut sum := 0
  for x in a do sum := sum * 31 + x
  for i in [0:n + 2] do sum := sum + a.getD i 1000
  if n % 2 == 1 then a := a.pop
  return (a, sum)

@[noinline] def runF (n : Nat) : Array Float × Float := Id.run do
  let mut a : Array Float := Array.replicate n 0.5
  for i in [0:n] do a := a.setIfInBounds i (a.getD i 0 + i.toFloat)
  for i in [1:n] do a := a.setIfInBounds i (a.getD i 0 + a.getD (i - 1) 0)
  a := a.push (-0.0)
  return (a, a.foldl (· + ·) 0)

@[noinline] def runUSize (n : Nat) : Array USize × List Float32 := Id.run do
  let mut a : Array USize := (Array.range n).map (·.toUSize)
  let mut f : Array Float32 := #[]
  for i in [0:n] do
    a := a.modify i (· * 7)
    f := f.push (i.toFloat32 * 0.25)
  let r := a.reverse
  return (a ++ r, f.toList.reverse)

@[noinline] def runPx (n : Nat) : Array Px × Nat := Id.run do
  let mut a : Array Px := #[]
  for i in [0:n] do a := a.push (mkPx i)
  let mut h := 7
  for i in [0:n] do
    let p := a.getD i default
    if p.r % 3 == 0 then a := a.setIfInBounds i { p with g := p.g + 1, a := p.a ^^^ 0x55 }
    a := a.swapIfInBounds i (n - 1 - i)
    h := (h * 31 + (a.getD (i * 2) ⟨1, 2, 3, 4⟩).a.toNat) % 1000003
  return (a, h)

@[noinline] def runCell (n : Nat) : Array Cell × Float := Id.run do
  let mut a := (Array.range n).map mkCell
  for i in [0:n * 2] do
    let j := i % (n + 1)
    let c := a.getD j default
    a := a.setIfInBounds j { c with pos.y := c.pos.y + c.pos.x, w := c.w * 2, on := !c.on, n := c.n + 1 }
  return (a, a.foldl (fun s c => s + c.pos.y + if c.on then 1 else 0) 0)

/-! An array held twice: writes must copy it, and the held copy must not change. -/

@[noinline] def shared (n : Nat) : List (Array Px) := Id.run do
  let mut a : Array Px := (Array.range n).map mkPx
  let mut held := [a]
  for i in [0:4] do
    a := a.setIfInBounds i ⟨9, 9, 9, i.toUInt16⟩
    held := a :: held
    a := a.push (mkPx (100 + i))
    a := a.swapIfInBounds i 0
  return a :: held
@[noinline] def sharedF (a : Array Float) : Array Float × Array Float × Array Float :=
  let b := a.setIfInBounds 0 1.5
  let c := b.setIfInBounds 1 2.5
  (a, b, c)
@[noinline] def sharedInStruct (n : Nat) : List (Array UInt64 × UInt64) := Id.run do
  let mut s : Array UInt64 × UInt64 := (Array.replicate n 5, 0)
  let mut out := []
  for i in [0:3] do
    out := s :: out
    s := (s.1.setIfInBounds i (s.2 + 1), s.2 + (s.1.getD i 0))
  return s :: out

/-! Arrays that leave: into closures, hashes, comparisons, higher-order functions and library code. -/

@[noinline] def escapes (n : Nat) : String := Id.run do
  let a : Array UInt64 := (Array.range n).map (fun i => i.toUInt64 * i.toUInt64)
  let f := fun (i : Nat) => a.getD i 99
  let b := a.map (· + 1)
  let z := (a.zip b).map fun (x, y) => x * y
  let s := (List.range (n + 2)).map (f ∘ (· * 2))
  return s!"{f 2} {f n} {hash a} {a == b} {z} {s} {a.contains 4} {a.any (· > 20)} {a.qsort (· > ·)} {(a.toSubarray 1 3).foldl (· + ·) 0} {a.back?} {a.extract 2 5} {a.toList.length} {a.max?}"
@[noinline] def pxEscapes (n : Nat) : String := Id.run do
  let a := (Array.range n).map mkPx
  let m := a.foldl (fun (m : List (UInt8 × Nat)) p => (p.r, p.a.toNat) :: m) []
  return s!"{hash a} {a == a.reverse} {a.reverse == (a.reverse.reverse).reverse} {m} {repr (a.filter (·.g > 10))} {(a.findIdx? (·.r == 3))} {repr (a.toList.head?)}"

/-! Out of bounds, empty, one element, and larger than any small capacity. -/

@[noinline] def edges (a : Array Px) (i : Nat) : List Px :=
  [a.getD i ⟨7, 7, 7, 7⟩, (a.setIfInBounds i ⟨1, 1, 1, 1⟩).getD i default, a.pop.getD 0 default, (a.push (mkPx i)).back!,
   (a[i]?).getD ⟨8, 8, 8, 8⟩, a.back?.getD ⟨6, 6, 6, 6⟩]

/-- Bubble sort: reads and swaps of the same array at close indices. -/
@[noinline] def bubble (a : Array Float32) : Array Float32 := Id.run do
  let mut a := a
  for i in [0:a.size] do
    for j in [0:a.size - 1 - i] do
      if a.getD j 0 > a.getD (j + 1) 0 then a := a.swapIfInBounds j (j + 1)
  return a

def main : IO Unit := do
  for n in [0, 1, 2, 3, 7, 16, 33] do
    IO.println s!"{run64 n}\n{runF n}\n{runUSize n}\n{repr (runPx n)}\n{repr (runCell n)}"
  for n in [0, 1, 5] do
    IO.println s!"{repr (shared n)}\n{sharedInStruct n}"
  IO.println s!"{sharedF #[]} {sharedF #[0.25, 0.75]} {sharedF #[3.5]}"
  for n in [0, 1, 2, 9] do
    IO.println s!"{escapes n}\n{pxEscapes n}"
  for i in [0, 1, 3, 1000000] do
    IO.println s!"{repr (edges #[] i)} {repr (edges ((Array.range 3).map mkPx) i)}"
  IO.println s!"{bubble #[3, 1.5, -2, 8, 0, 0.5, -0.25, 7]}"
  let (a, sum) := run64 5000
  IO.println s!"{a.size} {sum} {a.foldl (fun h x => (h ^^^ x) * 1099511628211) 14695981039346656037}"
  let (c, s) := runCell 2000
  IO.println s!"{c.size} {s} {repr (c.getD 1999 default)}"

#eval main
