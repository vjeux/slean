/-!
spec 015 FR120, spec 010 FR111: the functions of Lean's library that a program asks the runtime for, on numbers around a word's end and far past it, on
bit vectors of widths around 64, on texts that are no numbers. For some the runtime has no answer, and Lean's own code runs: a number of one word, a base
that isn't its, a rotation by a number that no word holds, a bit vector whose number has more bits than its width, which an axiom makes, a number below zero or
an object around a small one, which `unsafe` code makes. An argument that the function takes is there afterwards, where the program has it still, and nothing else holds it.
-/

axiom any {p : Prop} : p

/-- A bit vector of `w` bits with whatever number it's given. -/
@[noinline] def made (w n : Nat) : BitVec w := ⟨n, any⟩

@[noinline] def id' {α : Type} (x : α) : α := x

def nats : List Nat := [0, 1, 2, 3, 7, 10, 255, 2 ^ 31, 2 ^ 62, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 63 + 1, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 64 + 1, 10 ^ 19, 10 ^ 20 - 1, 10 ^ 20,
  2 ^ 127, 2 ^ 128 - 1, 2 ^ 128, 3 ^ 100, (3 ^ 100) ^ 2, (3 ^ 100) ^ 2 - 1, 10 ^ 77, 2 ^ 1000 + 12345]

def ints : List Int := nats.map Int.ofNat ++ nats.map fun n => -(Int.ofNat n)

def row (name : String) (all : List String) : IO Unit := do
  let one := ", ".intercalate all
  if one.length ≤ 400 then IO.println s!"{name}: {one}" else IO.println s!"{name}: {one.take 100} … {hash one}, {all.length} of them"

def ofNats : IO Unit := do
  let places := [0, 1, 31, 62, 63, 64, 65, 127, 128, 999, 1000, 1001, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 64, 2 ^ 70]
  row "testBit" (nats.map fun m => String.join (places.map fun n => if m.testBit n then "1" else "0"))
  row "sqrt" (nats.map fun n => s!"{n.sqrt}")
  row "roots" (nats.map fun n => s!"{(n * n).sqrt == n} {(n * n + 2 * n).sqrt == n} {(n * n - 1).sqrt}")
  row "repr" (nats.map fun n => n.repr)
  row "toString" (nats.map fun n => s!"{n + 5}")
  row "nextPowerOfTwo" (nats.map fun n => s!"{n.nextPowerOfTwo}")
  for base in [0, 2, 3, 4, 7, 8, 10, 11, 16, 17, 2 ^ 64] do
    row s!"toDigits {base}" (nats.map fun n => String.ofList (Nat.toDigits base n))
  row "toDigits 1" ([0, 1, 9].map fun n => String.ofList (Nat.toDigits 1 n))

def texts : List String := ["", "0", "00", "7", "1_000", "_1", "1_", "1__0", "12a", "a12", " 1", "1 ", "+1", "-1", "９", "9223372036854775807", "9223372036854775808",
  "18446744073709551615", "18446744073709551616", "00000000000000000000000000000000000000000000012", "1_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0",
  "123456789012345678901234567890123456789012345678901234567890123456789012345678901234567890", "12345678901234567890123456789012345678901234567890x", "1\x002"]

def ofTexts : IO Unit := do
  row "toNat?" (texts.map fun s => s!"{s.toNat?}")
  row "a part's" (texts.map fun s => s!"{((s ++ "77").toSlice.dropEnd 1).toNat?} {((("5" ++ s).toSlice.drop 1).takeWhile Char.isDigit).toNat?}")
  row "toNat!" ((texts.filter fun s => s.toNat?.isSome).map fun s => s!"{s.toNat!}")
  IO.println s!"{"12a".toNat!}"

def ofInts : IO Unit := do
  let counts := [0, 1, 2, 62, 63, 64, 65, 200, 2000]
  row "Int <<<" (ints.flatMap fun i => counts.map fun s => s!"{i <<< s}")
  row "Int >>>" (ints.flatMap fun i => (counts ++ [2 ^ 40, 2 ^ 63, 2 ^ 64]).map fun s => s!"{i >>> s}")
  row "Int not" (ints.map fun i => s!"{~~~i}")
  row "Int sign" (ints.map fun i => s!"{i.sign}")
  row "Int trailingZeros" (ints.map fun i => s!"{i.trailingZeros}")

/-- What the functions give for `x`, `y`, a number and an integer. -/
def ofVectors {w : Nat} (x y : BitVec w) (n : Nat) (i : Int) : List String :=
  let v {k : Nat} (z : BitVec k) := s!"{k}:{z.toNat}"
  [v (x + y), v (x - y), v (x * y), v (-x), v (~~~x), v (BitVec.allOnes w), s!"{x.msb}", s!"{x.toInt}", s!"{x.slt y}{x.sle y}{x.sle x}",
    v (x <<< n), v (x.sshiftRight n), v (x.extractLsb' n 70), v (x.extractLsb' 3 (w - 3)), v (x ++ y), v (x.append (BitVec.ofNat 70 n)), v (x.signExtend 40),
    v (x.signExtend (w + 70)), v (x.rotateLeft n), v (x.rotateRight n), v x.reverse, v x.clz, v x.ctz, v x.cpop, s!"{hash x}",
    s!"{(BitVec.adc x y true).1}{v (BitVec.adc x y false).2}", v (BitVec.ofNat w n), v (BitVec.ofInt w i)]

def vectors : IO Unit := do
  for w in [0, 1, 7, 8, 31, 32, 62, 63, 64, 65, 66, 100, 127, 128, 129, 200] do
    let of (n : Nat) := BitVec.ofNat w n
    let all := [of 0, of 1, of (2 ^ w - 1), of (2 ^ w / 2), of (2 ^ w / 2 - 1), of (3 ^ 200), of (5 ^ 90)]
    let counts := [0, 1, 5, w - 1, w, w + 1, 1000]
    row s!"{w} bits" (all.zip counts |>.flatMap fun (x, n) => all.flatMap fun y => ofVectors x y n (n - 2 ^ w))
  row "rotated far" ([63, 64, 100, 128].flatMap fun w => [2 ^ 63, 2 ^ 64, 2 ^ 64 + 3, 3 ^ 90].flatMap fun n =>
    let x := BitVec.ofNat w (3 ^ 200)
    [s!"{(x.rotateLeft n).toNat}", s!"{(x.rotateRight n).toNat}"])
  row "of a number that's an object" ([1, 8, 63, 64, 65].map fun w => s!"{(BitVec.ofNat w (3 ^ 300)).toNat} {(BitVec.ofInt w (-(3 ^ 300 : Nat))).toNat}")

/-- Bit vectors whose number has more bits than they do: what Lean's definitions say of such a number, step by step. -/
def tooLong : IO Unit := do
  for w in [8, 63, 64, 70, 128] do
    let (x, y) := (made w (2 ^ (w + 9) + 5), made w (2 ^ w + 2 ^ 130))
    let v {k : Nat} (z : BitVec k) := s!"{k}:{z.toNat}"
    row s!"too long for {w}" [v (x + y), v (x - y), v (x * y), v (~~~x), v (BitVec.not y), s!"{x.toInt}", v (x <<< 5), v (x.extractLsb' 2 70), v (x ++ y),
      v (x.rotateLeft 3), v (x.rotateRight 3), v (x.signExtend (w + 3)), s!"{x.slt y}{x.sle y}{x.msb}", v x.cpop]

unsafe def belowUnsafe (n : Nat) : Nat := unsafeCast (-(n : Int))
/-- `-n` where a natural number is asked for: only `unsafe` code makes one. -/
@[implemented_by belowUnsafe] opaque below (n : Nat) : Nat
unsafe def signedUnsafe (n : Nat) : String := if ptrAddrUnsafe n % 2 == 1 then toString n else s!"{(unsafeCast n : Int)}b"
/-- Such a number with its sign, and `b` for an object, which a sum is here, however small it came out. -/
@[implemented_by signedUnsafe] opaque signed (n : Nat) : String

/-- Numbers that aren't as Lean makes them: objects around small ones, and those below zero. -/
def notAsLeans : List Nat :=
  [0, 5, 127, 2 ^ 63 - 1].map (fun n => below (2 ^ 70) + (2 ^ 70 + n)) ++ [1, 2 ^ 31 + 5, 2 ^ 63, 2 ^ 64, 2 ^ 70 + 3, 2 ^ 128 - 1, 3 ^ 200].map below

/-- What Lean's definitions say of them, step by step. -/
def ofOthers : IO Unit := do
  for a in notAsLeans do
    let bits := String.join ([0, 2, 31, 62, 63, 64, 65, 2 ^ 70].map fun n => if a.testBit n then "1" else "0")
    row (signed a) [bits, signed a.sqrt, a.repr, s!"{a}", String.ofList (Nat.toDigits 10 a), String.ofList (Nat.toDigits 16 a), signed a.nextPowerOfTwo,
      signed (BitVec.ofNat 8 a).toNat, signed (BitVec.ofNat 70 a).toNat]

/-- `x` is used after a function that takes it, and nothing else holds it then: said on standard error where that isn't so. -/
@[noinline] def lives (what : String) (x : Nat) : IO Unit := do
  let other := id' (x + 1)
  IO.println s!"{what}: {(dbgTraceIfShared what x) % 1000003} {other % 1000003}"

@[noinline] def livesInt (what : String) (x : Int) : IO Unit := do
  let other := id' (x + 1)
  IO.println s!"{what}: {(dbgTraceIfShared what x) % 1000003} {other % 1000003}"

@[noinline] def taken (k : Nat) : IO Unit := do
  let x := id' (3 ^ k + 14); let s := toString x; lives s!"repr {s.length}" x
  let x := id' (3 ^ k + 1); let s := (Nat.toDigits 16 x).length; lives s!"toDigits {s}" x
  let x := id' (3 ^ k + 2); let s := (Nat.toDigits 7 x).length; lives s!"toDigits 7 {s}" x
  let w := id' 700
  let x := id' (3 ^ k + 3); let i := (BitVec.ofNatLT x any : BitVec w).toInt % 1009; lives s!"toInt {i}" x
  let (x, y) := (id' (3 ^ k + 4), id' (3 ^ k + 5)); let b := (BitVec.ofNatLT x any : BitVec w).slt (BitVec.ofNatLT y any); lives s!"slt {b}" x; lives "its second" y
  let (x, y) := (id' (3 ^ k + 6), id' (3 ^ k + 7)); let b := (BitVec.ofNatLT x any : BitVec w).sle (BitVec.ofNatLT y any); lives s!"sle {b}" x; lives "its second" y
  let x := id' (3 ^ k + 8); let r := ((BitVec.ofNatLT x any : BitVec w).sshiftRight 5).toNat % 1009; lives s!"sshiftRight {r}" x
  let x := id' (3 ^ k + 9); let r := ((BitVec.ofNatLT x any : BitVec w).signExtend 800).toNat % 1009; lives s!"signExtend {r}" x
  let (x, y) := (id' (3 ^ k + 10), id' (3 ^ k + 11))
  let r := (BitVec.adc (BitVec.ofNatLT x any : BitVec w) (BitVec.ofNatLT y any) true).2.toNat % 1009; lives s!"adc {r}" x; lives "its second" y
  let x := id' (-(3 ^ k + 12 : Nat) : Int); let z := x.trailingZeros; livesInt s!"trailingZeros {z}" x
  let x := id' (3 ^ k + 13); let c := (BitVec.ofNatLT x any : BitVec w).cpop.toNat; lives s!"cpop {c}" x

def operations : IO Unit := do
  ofNats; ofTexts; ofInts; vectors; tooLong; ofOthers
  for k in [10, 41, 100, 400] do taken k

/-- `main` with these arguments in a process of its own, where a panic says no backtrace, whose addresses differ from run to run. -/
def inChild (args : Array String) : IO Unit := do
  let out ← IO.Process.output { cmd := (← IO.appPath).toString, args, env := #[("LEAN_BACKTRACE", "0")] }
  IO.print s!"exit code {out.exitCode}\n{out.stderr}{out.stdout}"

def main (args : List String) : IO Unit :=
  if args == ["operations"] then operations else inChild #["operations"]

#eval show IO Unit from do
  unless (← IO.getEnv "LEAN_BACKTRACE") == some "0" do
    inChild #["--run", "numbers_the_runtime_computes.lean", "operations"]
