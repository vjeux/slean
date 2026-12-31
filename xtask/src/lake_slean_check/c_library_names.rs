//! Step 127 (spec 015 FR80): programs in which a package exports a function under a name of the C or the math library.
//! Lean's own functions of floats are C's of those names, so the program's own may be run for them, and which are is the
//! C compiler's to say: stock Lean's clang computes `fabs` in place, and `sqrt` of what has a root.
//!
//! It also makes other calls than those that are written there, and works some values out itself, on a Mac and on ARM more of them than elsewhere: what slean's code doesn't do, which calls each function
//! as it's written (DIFFERENCES.md, "The last bit of `sin`, `^` and the like in compiled code"). So stock's side is its own C, by its own clang, which is told to do as it's written ([`as_written`]).

use std::path::Path;

/// The names of functions of one float, of one of 32 bits, of two, and of three machine words. Not among them is what
/// Lean's runtime calls: with a `memcpy`, `memset` or `strlen` of its own stock's program crashes or hangs, with a
/// `memcmp` or `bcmp` it compares addresses, and with a `scalbn` its `Float.scaleB` is wrong, where slean's is right.
const ONE: &str = "sin cos tan asin acos atan sinh cosh tanh exp exp2 exp10 pow10 log log2 log10 sqrt cbrt fabs floor ceil round rint trunc nearbyint significand logb expm1 log1p sincos";
const ONE_OF_32: &str =
    "sinf cosf tanf expf exp2f logf sqrtf fabsf floorf ceilf roundf rintf truncf nearbyintf";
const TWO: &str = "pow fmod atan2 hypot fmin fmax copysign";
const WORDS: &str = "memmove abs labs";

/// What stock's clang is told for the C of `Uses`: to call each function that's written there, whatever it knows of it and of its argument. The four that every C compiler computes in place stay so,
/// and `sqrt` is called of what has no root.
pub(super) fn as_written() -> String {
    let all = slean_ir::abi::LIBM_NATIVES.iter();
    let called = all.filter(|f| !["fabs", "fabsf", "sqrt", "sqrtf"].contains(f));
    let told: String = called.map(|f| format!(", \"-fno-builtin-{f}\"")).collect();
    format!("moreLeancArgs = [\"-fmath-errno\"{told}]")
}

/// Lean's functions of floats and whatever else becomes calls in C, of the namespace `NS`. (`rootOf` as a value would be `Float.sqrt`, whose code is Lean's library's: on a Mac official Lean's computes it in place, and nobody can tell its
/// clang now.)
const USES: &str = "namespace NS
@[noinline] def floats (x y : Float) : List Float :=
  [x.sin, x.cos, x.tan, x.asin, x.acos, x.atan, x.sinh, x.cosh, x.tanh, x.exp, x.exp2, x.log, x.log2, x.log10, x.sqrt, x.cbrt,
   x.abs, x.floor, x.ceil, x.round, x.pow y, Float.atan2 x y, x.scaleB 3, x.frExp.1, x + y, x * y, x / y, x - y, -x, x ^ 2.0,
   x ^ 0.5, x.abs.sqrt, max x y, min x y]
@[noinline] def floats32 (x y : Float32) : List Float32 :=
  [x.sin, x.cos, x.tan, x.exp, x.exp2, x.log, x.sqrt, x.abs, x.floor, x.ceil, x.round, x.pow y, x + y, -x, x ^ (2.0 : Float32)]
@[noinline] def pair (x : Float) : Float × Float := (x.sin, x.cos)
@[noinline] def mapped (fs : List (Float → Float)) (x : Float) : List Float := fs.map (· x)
@[noinline] def rootOf (x : Float) : Float := x.sqrt
@[noinline] def floorOf (x : Float) : Float := x.floor
def powOf (n : UInt8) (x : Float) : Float := n.toFloat ^ x
def ofByte (n : UInt8) (f : Fin 6) : Float32 :=
  let x := n.toFloat32
  match f with | 0 => x.sin | 1 => x.cos | 2 => x.tan | 3 => x.sinh | 4 => x.cosh | 5 => x.log10
@[noinline] def known (x : Float) (y : Float32) (n : UInt8) : List Float × List Float32 :=
  ([powOf 2 x, powOf 4 x, powOf 10 x, x.toUInt8.toFloat.exp2, n.toFloat.exp2],
   [ofByte 195 0, ofByte 193 1, ofByte 224 2, ofByte 15 3, ofByte 10 4, ofByte 250 5, y.toFloat.floor.toFloat32, y.abs.toFloat.sqrt.toFloat32])
structure S where (a b c d e f g h : UInt64) (i j k : UInt32) (s t : String) deriving Repr
@[noinline] def bump (s : S) : S := { s with a := s.a + 1, t := s.t ++ s.s }
@[noinline] def bytes (n : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.mk #[1, 2, 3]
  for i in [0:n] do b := b.push i.toUInt8
  return b ++ b.extract 1 5
@[noinline] def words (n : Nat) : Array UInt64 := Id.run do
  let mut a := Array.replicate n (0 : UInt64)
  for i in [0:n] do a := a.set! i (i.toUInt64 * 7)
  return a
@[noinline] def ints (x : Float) : List Int :=
  [x.toInt64.toInt, x.toInt8.toInt, x.toUInt64.toNat, x.toUInt8.toNat, x.abs.floor.toUInt32.toNat, Int.natAbs (-5), (-7 : Int) / 2]
def all : IO Unit := do
  let least := Float.ofBits 1
  for (x, y) in [(0.5, 2.0), (2.5, -1.5), (-2.5, 3.0), (1e10, 0.25), (7.0, 7.0), (0.0, -0.0), (-0.0, 1.0), (0.0 / 0.0, 1.0),
      (1.0 / 0.0, 2.0), (-1.0 / 0.0, 2.0), (least, 1.0), (-least, 1.0), (2.2250738585072014e-308, 0.5)] do
    let of (xs : List Float) := xs.map (·.toBits)
    let (s, c) := pair x
    IO.println s!\"NS {x.toBits} {of (floats x y)} {(floats32 x.toFloat32 y.toFloat32).map (·.toBits)} {of [s, c]} {of (mapped [rootOf, Float.abs, Float.sin, floorOf] x)} {ints x}\"
  for i in [0:200] do
    let x := i.toFloat / 10 - 10
    let (a, b) := known x x.toFloat32 i.toUInt8
    IO.println s!\"NS {x} {a.map (·.toBits)} {b.map (·.toBits)}\"
  let s : S := { a := 1, b := 2, c := 3, d := 4, e := 5, f := 6, g := 7, h := 8, i := 9, j := 10, k := 11, s := \"xy\", t := \"z\" }
  IO.println s!\"NS {repr (bump s)} {(bytes 20).toList} {(words 12).toList} {decide ((\"abc\" ++ \"abd\") < \"abce\")} {\"héllo\".length}\"
end NS
";

/// What is wrong with what these programs print, beside stock Lean's: `Uses`, which slean compiles itself, and `UsesC`,
/// which a C compiler makes of its C. And a package's own function is run where its module calls it by its name in Lean.
/// (Stock's program computes `fabs` for `E.fabs` too.)
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    // Each function's name, its parameters and type, what it gives, and a call and what that gives.
    let mut functions = Vec::new();
    for f in ONE.split(' ') {
        functions.push((f, "(x : Float) : Float", "x + 1000", "0.5", "1000.500000"));
    }
    for f in ONE_OF_32.split(' ') {
        functions.push((
            f,
            "(x : Float32) : Float32",
            "x + 1000",
            "0.5",
            "1000.500000",
        ));
    }
    for f in TWO.split(' ') {
        functions.push((
            f,
            "(x y : Float) : Float",
            "x + y + 1000",
            "0.5 2",
            "1002.500000",
        ));
    }
    functions.push((
        "ldexp",
        "(x : Float) (y : UInt32) : Float",
        "x + 1000",
        "0.5 2",
        "1000.500000",
    ));
    functions.push((
        "fma",
        "(x y z : Float) : Float",
        "x + 1000",
        "0.5 2 3",
        "1000.500000",
    ));
    for f in WORDS.split(' ') {
        functions.push((f, "(a b c : USize) : USize", "a", "7 2 0", "7"));
    }
    let printed = |side: &str, lake: &Path, env: &[(&str, &str)]| -> Result<Vec<String>, String> {
        let ws = scratch.join(side);
        let mut toml = "name = \"cnames\"\n".to_string();
        for lib in [
            "name = \"Uses\"",
            "name = \"UsesC\"",
            "name = \"E\"\nglobs = [\"E.+\"]",
        ] {
            toml += &format!("[[lean_lib]]\n{lib}\n");
        }
        super::write(&ws.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
        super::write(&ws.join("Uses.lean"), &USES.replace("NS", "Uses"))?;
        let c = "@[extern c inline \"#1 + 1\"] def next (n : UInt32) : UInt32 := n + 1\n@[noinline] def inC (n : UInt32) : UInt32 := next n\n";
        super::write(&ws.join("UsesC.lean"), &(USES.replace("NS", "UsesC") + c))?;
        let mut args = vec!["build".to_string()];
        for (f, ty, gives, call, _) in &functions {
            toml += &format!("[[lean_exe]]\nname = \"x_{f}\"\nroot = \"M.{f}\"\n");
            args.push(format!("x_{f}"));
            let own = format!("@[noinline, export {f}] def E.{f} {ty} := {gives}\n");
            super::write(&ws.join(format!("E/{f}.lean")), &own)?;
            let main = format!(
                "import E.{f}\nimport Uses\nimport UsesC\ndef main : IO Unit := do\n  IO.println s!\"own {{E.{f} {call}}}\"\n  Uses.all\n  UsesC.all\n"
            );
            super::write(&ws.join(format!("M/{f}.lean")), &main)?;
        }
        if env.contains(&super::REFERENCE) {
            toml = format!("{}\n{toml}", as_written());
        }
        super::write(&ws.join("lakefile.toml"), &toml)?;
        let args: Vec<&str> = args.iter().map(String::as_str).collect();
        let built = super::run_in(&ws, lake, &args, env)?;
        if built.code != 0 {
            return Err(format!("{side}: {}{}", built.out, built.err));
        }
        let run = |f: &str| {
            let program = ws.join(format!(".lake/build/bin/x_{f}"));
            let ran = super::run_in(&ws, &program, &[], &[])?;
            Ok(format!("exit {}\n{}{}", ran.code, ran.out, ran.err))
        };
        functions.iter().map(|f| run(f.0)).collect()
    };
    let stock = printed("stock", &super::reference_lake()?, &[super::REFERENCE])?;
    let own = printed("own", lake, &[sysroot])?;
    let mut wrong = Vec::new();
    for (((f, _, _, _, right), stock), own) in functions.iter().zip(&stock).zip(&own) {
        let runs = |s: &str| s.lines().any(|l| l == format!("own {right}"));
        if !runs(own) {
            let line = own.lines().nth(1);
            wrong.push(format!(
                "`E.{f}`, exported as `{f}`, gives {line:?}, not {right}"
            ));
        }
        let rest = |s: &str| -> Vec<String> {
            let lines = s.lines().filter(|l| !l.starts_with("own "));
            lines.map(str::to_string).collect()
        };
        let (stock, own) = (rest(stock), rest(own));
        for (stock, own) in stock.iter().zip(&own).filter(|(a, b)| a != b).take(2) {
            wrong.push(format!(
                "beside an exported `{f}`:\n  slean: {own}\n  stock: {stock}"
            ));
        }
        if stock.len() != own.len() || stock.len() < 428 {
            wrong.push(format!(
                "beside an exported `{f}`: {} lines, stock's {}",
                own.len(),
                stock.len()
            ));
        }
    }
    Ok(wrong)
}
