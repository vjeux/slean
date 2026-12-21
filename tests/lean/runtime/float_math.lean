/-!
spec 010 FR3, FR67: every function of `Float` and `Float32` gives the results stock Lean gives on
the same machine, on random bits, on values from -100 to 100 and on values around 1. A C library
chooses the results of most of them, and its versions differ, so the output is stock Lean's own run
and no table. Each line is one function over one range: a hash for each 1,000 results, so that a
difference names its function.

The program runs interpreted (`lean --run`) on 2,000 values a line, and compiled (`lean -c`, `leanc`)
on 20,000. slean's Linux binaries and the programs linked with its runtime called Rust's `cbrt` in
place of the C library's: `Float32.cbrt` differed from Lean's on one value in ten.
-/

def prog : String := r#"/-- The `i`-th 64 random bits. -/
def bits (i : Nat) : UInt64 := Id.run do
  let mut s : UInt64 := 0x9E3779B97F4A7C15 * (i.toUInt64 + 1)
  s := (s ^^^ (s >>> 30)) * 0xBF58476D1CE4E5B9
  s := (s ^^^ (s >>> 27)) * 0x94D049BB133111EB
  return s ^^^ (s >>> 31)

/-- Random bits, small values of either sign, and values around 1. -/
def input (kind i : Nat) : Float :=
  let u := bits i
  match kind with
  | 0 => .ofBits u
  | 1 => (u >>> 11).toFloat * 1.1102230246251565e-16 * 200 - 100
  | _ => (u >>> 11).toFloat * 1.1102230246251565e-16 * 2.2 - 1.1

def input32 (kind i : Nat) : Float32 :=
  match kind with
  | 0 => .ofBits (bits i).toUInt32
  | _ => (input kind i).toFloat32

/-- A line of hashes, one for each 1,000 results of `f`. -/
def row (blocks : Nat) (name : String) (kind : Nat) (f : Nat → UInt64) : IO Unit := do
  let mut line := s!"{name} {kind}:"
  for block in [0:blocks] do
    let mut h : UInt64 := 7
    for i in [0:1000] do
      h := mixHash h (f (1000 * block + i))
    line := line ++ s!" {h}"
  IO.println line

def unary : List (String × (Float → Float)) :=
  [("sin", .sin), ("cos", .cos), ("tan", .tan), ("asin", .asin), ("acos", .acos), ("atan", .atan),
   ("sinh", .sinh), ("cosh", .cosh), ("tanh", .tanh), ("asinh", .asinh), ("acosh", .acosh),
   ("atanh", .atanh), ("exp", .exp), ("exp2", .exp2), ("log", .log), ("log2", .log2),
   ("log10", .log10), ("sqrt", .sqrt), ("cbrt", .cbrt), ("ceil", .ceil), ("floor", .floor),
   ("round", .round), ("abs", .abs), ("neg", .neg)]

def unary32 : List (String × (Float32 → Float32)) :=
  [("sin", .sin), ("cos", .cos), ("tan", .tan), ("asin", .asin), ("acos", .acos), ("atan", .atan),
   ("sinh", .sinh), ("cosh", .cosh), ("tanh", .tanh), ("asinh", .asinh), ("acosh", .acosh),
   ("atanh", .atanh), ("exp", .exp), ("exp2", .exp2), ("log", .log), ("log2", .log2),
   ("log10", .log10), ("sqrt", .sqrt), ("cbrt", .cbrt), ("ceil", .ceil), ("floor", .floor),
   ("round", .round), ("abs", .abs), ("neg", .neg)]

def binary : List (String × (Float → Float → Float)) :=
  [("pow", .pow), ("atan2", .atan2), ("add", .add), ("sub", .sub), ("mul", .mul), ("div", .div),
   ("minimum", .minimum), ("maximum", .maximum), ("minimumNumber", .minimumNumber),
   ("maximumNumber", .maximumNumber), ("fma", fun a b => .fma a b a)]

def binary32 : List (String × (Float32 → Float32 → Float32)) :=
  [("pow", .pow), ("atan2", .atan2), ("add", .add), ("sub", .sub), ("mul", .mul), ("div", .div),
   ("minimum", .minimum), ("maximum", .maximum), ("minimumNumber", .minimumNumber),
   ("maximumNumber", .maximumNumber), ("fma", fun a b => .fma a b a)]

/-- The functions through closures (their boxed forms), as a higher-order program calls them. -/
def boxed (blocks : Nat) : IO Unit := do
  for kind in [0, 1, 2] do
    for (name, f) in unary do row blocks s!"Float.{name}" kind fun i => (f (input kind i)).toBits
    for (name, f) in unary32 do
      row blocks s!"Float32.{name}" kind fun i => (f (input32 kind i)).toBits.toUInt64
    for (name, f) in binary do
      row blocks s!"Float.{name}" kind fun i => (f (input kind i) (input kind (i + 7))).toBits
    for (name, f) in binary32 do
      row blocks s!"Float32.{name}" kind fun i => (f (input32 kind i) (input32 kind (i + 7))).toBits.toUInt64

/-- The functions whose results a C library chooses, called by name (their unboxed forms), and the
ones that take or make other values. -/
def direct (blocks : Nat) : IO Unit := do
  for kind in [0, 1, 2] do
    row blocks "direct Float" kind fun i =>
      let a := input kind i
      let h := mixHash a.sin.toBits (mixHash a.cos.toBits (mixHash a.tan.toBits a.atan.toBits))
      let h := mixHash h (mixHash a.asin.toBits (mixHash a.acos.toBits a.cbrt.toBits))
      let h := mixHash h (mixHash a.sinh.toBits (mixHash a.cosh.toBits a.tanh.toBits))
      let h := mixHash h (mixHash a.asinh.toBits (mixHash a.acosh.toBits a.atanh.toBits))
      let h := mixHash h (mixHash a.exp.toBits (mixHash a.exp2.toBits a.log.toBits))
      let h := mixHash h (mixHash a.log2.toBits (mixHash a.log10.toBits a.sqrt.toBits))
      let h := mixHash h (mixHash a.floor.toBits (mixHash a.ceil.toBits a.round.toBits))
      mixHash h (mixHash (a.pow (input kind (i + 7))).toBits (a.atan2 (input kind (i + 7))).toBits)
    row blocks "direct Float32" kind fun i =>
      let a := input32 kind i
      let h := mixHash32 a.sin.toBits (mixHash32 a.cos.toBits (mixHash32 a.tan.toBits a.atan.toBits))
      let h := mixHash32 h (mixHash32 a.asin.toBits (mixHash32 a.acos.toBits a.cbrt.toBits))
      let h := mixHash32 h (mixHash32 a.sinh.toBits (mixHash32 a.cosh.toBits a.tanh.toBits))
      let h := mixHash32 h (mixHash32 a.asinh.toBits (mixHash32 a.acosh.toBits a.atanh.toBits))
      let h := mixHash32 h (mixHash32 a.exp.toBits (mixHash32 a.exp2.toBits a.log.toBits))
      let h := mixHash32 h (mixHash32 a.log2.toBits (mixHash32 a.log10.toBits a.sqrt.toBits))
      let h := mixHash32 h (mixHash32 a.floor.toBits (mixHash32 a.ceil.toBits a.round.toBits))
      (mixHash32 h (mixHash32 (a.pow (input32 kind (i + 7))).toBits
        (a.atan2 (input32 kind (i + 7))).toBits)).toUInt64
    row blocks "scaleB" kind fun i =>
      let e := Int.ofNat ((bits (i + 3)) % 2300).toNat - 1150
      mixHash ((input kind i).scaleB e).toBits ((input32 kind i).scaleB (e / 7)).toBits.toUInt64
    row blocks "frExp" kind fun i =>
      let (m, e) := (input kind i).frExp
      let (m32, e32) := (input32 kind i).frExp
      mixHash (mixHash m.toBits e.toInt64.toUInt64) (mixHash m32.toBits.toUInt64 e32.toInt64.toUInt64)
    row blocks "toString" kind fun i => mixHash (toString (input kind i)).hash (toString (input32 kind i)).hash
    row blocks "conversions" kind fun i =>
      let (a, b) := (input kind i, input32 kind i)
      mixHash (mixHash a.toUInt64 (mixHash a.toInt64.toUInt64 a.toUInt32.toUInt64))
        (mixHash b.toUInt64 (mixHash b.toInt32.toUInt32.toUInt64 (mixHash a.toFloat32.toBits.toUInt64 b.toFloat.toBits)))
  row blocks "ofScientific" 0 fun i =>
    let u := bits i
    let (m, e) := ((u >>> 20).toNat ^ (1 + (u % 3).toNat), ((u >>> 3) % 340).toNat)
    mixHash (Float.ofScientific m (u % 2 == 0) e).toBits (Float32.ofScientific m (u % 2 == 0) (e / 8)).toBits.toUInt64
  row blocks "ofInt" 0 fun i =>
    let u := bits i
    let n : Int := (Int.ofNat u.toNat) * (Int.ofNat (bits (i + 1)).toNat) ^ (u % 4).toNat - 2 ^ 90
    mixHash (Float.ofInt n).toBits (Float32.ofInt n).toBits.toUInt64
where
  mixHash32 (a b : UInt32) : UInt32 := (mixHash a.toUInt64 b.toUInt64).toUInt32

def main (args : List String) : IO Unit := do
  let some blocks := args.head?.bind String.toNat? | throw <| .userError "usage: BLOCKS"
  boxed blocks
  direct blocks
"#

#eval show IO Unit from do
  IO.FS.writeFile "float_math_prog.lean" prog
  let lean ← IO.appPath
  let some bin := lean.parent | throw <| .userError "no toolchain bin directory"
  let run ← IO.Process.output {
    cmd := lean.toString
    args := #["--run", "float_math_prog.lean", "2"]
  }
  IO.println s!"lean --run: exit code {run.exitCode}"
  IO.print run.stdout
  let compile ← IO.Process.output {
    cmd := lean.toString
    args := #["-c", "float_math_prog.c", "float_math_prog.lean"]
  }
  IO.println s!"lean -c: exit code {compile.exitCode}"
  let link ← IO.Process.output {
    cmd := (bin / "leanc").toString
    args := #["-O3", "-DNDEBUG", "-o", "float_math_prog", "float_math_prog.c"]
  }
  IO.println s!"leanc: exit code {link.exitCode}"
  let run ← IO.Process.output { cmd := "./float_math_prog", args := #["20"] }
  IO.print run.stdout
  IO.println s!"compiled: exit code {run.exitCode}"
