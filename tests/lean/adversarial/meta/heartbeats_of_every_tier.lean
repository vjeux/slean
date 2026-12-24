import Std.Data.HashMap
import Lean.Elab.GuardMsgs

/-!
What a function costs in heartbeats, by slean at most what it costs by Lean, whoever runs it: slean interprets a function
first, compiles it quickly once it has run some thousand times, and thoroughly later (spec 015 FR2). Lean interprets the
functions of this file all the while. Each runs 1,000, then 6,000 and then 60,000 times, and prints the most that a hundred
runs may cost, and what they cost instead where that's more. In Lean a small object is one heartbeat; a closure is none; a
`UInt64`, a `USize` or a `Float` that goes into native code or comes out of it is one, as the interpreter puts it in an
object there; and what Lean's own functions, which are native code, give each other is none (slean interprets some of
those, such as `#guard_msgs`' own copy of `Lean.Diff.diff`, for strings). Since 4.37 Lean's interpreter calculates with a
`UInt64` and a `USize` by itself, without an object.
-/

def usizeAdd (n : Nat) : Nat := Id.run do
  let mut x : USize := 1
  for _ in [0:n] do x := x + 3
  return x.toNat

def usizeEq (n : Nat) : Nat := Id.run do
  let mut x : Nat := 1
  let u : USize := n.toUSize
  for i in [0:n] do x := if u == (if i % 2 == 0 then 1 else 2) then x + 1 else x
  return x

def uint64Mul (n : Nat) : Nat := Id.run do
  let mut x : UInt64 := 1
  for _ in [0:n] do x := (x ^^^ 3) * 5
  return x.toNat

def uint32Add (n : Nat) : Nat := Id.run do
  let mut x : UInt32 := 1
  for _ in [0:n] do x := x + 3
  return x.toNat

def floatAdd (n : Nat) : Nat := Id.run do
  let mut x : Float := 1
  for _ in [0:n] do x := x + 3
  return x.toUInt64.toNat

def float32Add (n : Nat) : Nat := Id.run do
  let mut x : Float32 := 1
  for _ in [0:n] do x := x + 3
  return x.toUInt64.toNat

def arraySum (n : Nat) : Nat := Id.run do
  let mut x : Nat := 1
  for y in Array.replicate n 3 do x := x + y
  return x

def arrayFoldl (n : Nat) : Nat := (Array.replicate n 3).foldl (fun a b => a + b) 0

def mixHashes (n : Nat) : Nat := Id.run do
  let mut x : UInt64 := 1
  for _ in [0:n] do x := mixHash x (hash "abc")
  return x.toNat % 7

def closures (n : Nat) : Nat := Id.run do
  let mut x : Nat := 1
  let mut f : Nat → Nat := id
  for i in [0:n] do f := fun y => y + i
  return f x

def pairs (n : Nat) : Nat := Id.run do
  let mut x := (1, 2)
  for i in [0:n] do x := (x.2 + i, x.1)
  return x.1

def bytes (n : Nat) : Nat := Id.run do
  let mut b := ByteArray.empty
  for i in [0:n] do b := b.push i.toUInt8
  return b.size

def strings (n : Nat) : Nat := Id.run do
  let mut s := ""
  for _ in [0:n] do s := s.push 'a'
  return s.length

def bigNumbers (n : Nat) : Nat := Id.run do
  let mut x := 2 ^ 70
  for i in [0:n] do x := x + i
  return x % 10

/-- `f` on each of `0`, …, `n - 1`. -/
@[noinline] def each (f : Nat → Nat) (n : Nat) : Nat := Id.run do
  let mut s := 0
  for i in [0:n] do s := s + f i
  return s

@[noinline] def listsEqual (i : Nat) : Nat := if [i, 2] = [i, 1] then 1 else 0
@[noinline] def listLess (i : Nat) : Nat := if [i, 2] < [i, 1] then 1 else 0
@[noinline] def aList (i : Nat) : Nat := match [i, i + 1] with | [] => 0 | a :: _ => a
@[noinline] def arrayContains (i : Nat) : Nat := if #[1, 2, i].contains 5 then 1 else 0
@[noinline] def hashInsert (i : Nat) : Nat := (({} : Std.HashMap Nat Nat).insert i i).size
@[noinline] def stringHash (i : Nat) : Nat := (toString i).hash.toNat % 7
@[noinline] def nameHash (i : Nat) : Nat := (Lean.Name.mkNum `a.b i).hash.toNat % 5
@[noinline] def ofScientific (i : Nat) : Nat := (Float.ofScientific (i + 15) true 1).toUInt64.toNat
@[noinline] def usizeOf (i : Nat) : Nat := i.toUSize.toNat
@[noinline] def splitOn (i : Nat) : Nat := (s!"a{i},b,c".splitOn ",").length
@[noinline] def random (i : Nat) : Nat := (randNat (mkStdGen i) 0 10).1
@[noinline] def diff (i : Nat) : Nat := (Lean.Diff.diff #["a", "b"] #["a", s!"{i}"]).size

@[noinline] def beats (f : Nat → Nat) (n : Nat) : IO Nat := do
  let before ← IO.getNumHeartbeats
  let r := f n
  if r == 123456789 then IO.println "!"
  return (← IO.getNumHeartbeats) - before

/-- The heartbeats of `f n` that `f 0` hasn't, per `n`. -/
def cost (f : Nat → Nat) (n : Nat) : IO Nat := do
  let _ ← beats f 2
  let none ← beats f 0
  return ((← beats f n) - none) * 100 / n

/-- `most`: the heartbeats of a hundred runs in Lean, up to 4.36 and, where that's another number, `now`. A third more is
no matter: what has to go is a proof that Lean finds within its limit and slean doesn't. -/
def report (what : String) (most : Nat) (f : Nat → Nat) (now := most) : IO Unit := do
  let most := if Lean.version.minor < 37 then most else now
  let costs := [← cost f 1000, ← cost f 6000, ← cost f 60000]
  let more := costs.filter (· > most + most / 3 + 5)
  IO.println s!"{what}: {if more.isEmpty then s!"at most {most}" else s!"{costs}"}"

#eval do
  report "usizeAdd" 300 usizeAdd (now := 0)
  report "usizeEq" 200 usizeEq (now := 0)
  report "uint64Mul" 600 uint64Mul (now := 0)
  report "uint32Add" 0 uint32Add
  report "floatAdd" 300 floatAdd
  report "float32Add" 300 float32Add
  report "arraySum" 600 arraySum (now := 0)
  report "arrayFoldl" 600 arrayFoldl (now := 0)
  report "mixHashes" 300 mixHashes
  report "closures" 0 closures
  report "pairs" 0 pairs
  report "bytes" 0 bytes
  report "strings" 0 strings
  report "bigNumbers" 100 bigNumbers
  report "listsEqual" 200 (each listsEqual)
  report "listLess" 200 (each listLess)
  report "aList" 0 (each aList)
  report "arrayContains" 2100 (each arrayContains) (now := 0)
  report "hashInsert" 2600 (each hashInsert) (now := 300)
  report "stringHash" 250 (each stringHash)
  report "nameHash" 250 (each nameHash)
  report "ofScientific" 400 (each ofScientific)
  report "usizeOf" 200 (each usizeOf) (now := 0)
  report "splitOn" 300 (each splitOn)
  report "random" 400 (each random)
  report "diff" 2300 (each diff)
