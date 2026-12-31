//! Step 158 (spec 003 FR26): programs whose modules call C code of their package, by slean's `lake` and by stock Lake. slean compiles such a
//! module from its IR, with calls of the C functions by their names; from its C, as before, where more than that is in its C. The
//! programs print the same, or neither `lake` makes one.

use super::{REFERENCE, run_in, write};
use slean_base::random::Random;
use std::path::Path;

const LAKEFILE: &str = r#"import Lake
open System Lake DSL
package cx
lean_lib Calls
lean_lib Uses
lean_lib Drawn
lean_lib Renames where
  moreLeancArgs := #["-Dcx_add=cx_other"]
def object (pkg : NPackage n) (name : String) : FetchM (Job FilePath) := do
  let src ← inputTextFile <| pkg.dir / s!"{name}.c"
  buildLeanO (pkg.buildDir / s!"{name}.o") src #[] #["-fPIC", "-O2"]
target ffi.o pkg : FilePath := object pkg "ffi"
target small.o pkg : FilePath := object pkg "small"
target drawn.o pkg : FilePath := object pkg "drawn"
extern_lib ffi pkg := do
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "ffi") #[← ffi.o.fetch, ← small.o.fetch, ← drawn.o.fetch]
lean_exe byhand where root := `ByHand
lean_exe drawn where root := `DrawnMain
lean_exe copies where root := `Copies
"#;

/// C by hand: arguments and results of each type, owned and borrowed objects, `IO`, a closure that C calls, calls back into Lean, and a
/// chain of calls between the two that is as deep as it's long unless both jump.
const C: &str = r#"#include <lean/lean.h>
LEAN_EXPORT uint8_t cx_i8(uint8_t a) { return (uint8_t)(-(int8_t)a); }
LEAN_EXPORT uint64_t cx_i64(uint64_t a) { return (uint64_t)(((int64_t)a) >> 3); }
LEAN_EXPORT uint8_t cx_u8(uint8_t a, uint8_t b) { return a - b; }
LEAN_EXPORT uint64_t cx_u64(uint64_t a, uint32_t b) { return a + ((uint64_t)b << 32); }
LEAN_EXPORT uint8_t cx_not(uint8_t a) { return !a; }
LEAN_EXPORT lean_object *cx_pair(lean_object *a, lean_object *b) {
  lean_object *p = lean_alloc_ctor(0, 2, 0);
  lean_ctor_set(p, 0, a);
  lean_ctor_set(p, 1, b);
  return p;
}
LEAN_EXPORT lean_object *cx_size(b_lean_obj_arg a) { return lean_box(lean_array_size(a)); }
LEAN_EXPORT uint32_t cx_len(b_lean_obj_arg s) { return (uint32_t)lean_string_len(s); }
LEAN_EXPORT lean_object *cx_append(lean_object *s, b_lean_obj_arg t) { return lean_string_append(s, t); }
static uint64_t counter = 0;
LEAN_EXPORT lean_object *cx_next(uint64_t by) { counter += by; return lean_io_result_mk_ok(lean_box_uint64(counter)); }
LEAN_EXPORT lean_object *cx_fails(b_lean_obj_arg s) { lean_inc(s); return lean_io_result_mk_error(lean_mk_io_user_error(s)); }
LEAN_EXPORT lean_object *cx_apply(lean_object *f, lean_object *x) { return lean_apply_1(f, x); }
extern lean_object *cx_lean_twice(lean_object *);
LEAN_EXPORT lean_object *cx_calls_back(lean_object *n) { return cx_lean_twice(cx_lean_twice(n)); }
extern uint64_t cx_lean_down(uint64_t, uint64_t);
LEAN_EXPORT uint64_t cx_down(uint64_t n, uint64_t acc) { return n == 0 ? acc : cx_lean_down(n - 1, acc * 31 + n); }
"#;

/// What [`LEFT`]'s programs call: an object of its own, since the one above needs the module whose functions it calls.
const SMALL: &str = "#include <lean/lean.h>
LEAN_EXPORT uint32_t cx_add(uint32_t n) { return n + 10; }
LEAN_EXPORT uint32_t cx_other(uint32_t n) { return n + 20; }
LEAN_EXPORT lean_object *cx_erased(lean_object *n) { return n; }
";

const CALLS: &str = r#"@[extern "cx_i8"] opaque cx.i8 (a : Int8) : Int8
@[extern "cx_i64"] opaque cx.i64 (a : Int64) : Int64
@[extern "cx_u8"] opaque cx.u8 (a b : UInt8) : UInt8
/-- Two declarations of one C function. -/
@[extern "cx_u8"] opaque cx.again (a b : UInt8) : UInt8
@[extern "cx_u64"] opaque cx.u64 (a : UInt64) (b : UInt32) : UInt64
@[extern "cx_not"] opaque cx.not (a : Bool) : Bool
@[extern "cx_pair"] opaque cx.pair {α β : Type} (a : α) (b : β) : α × β := (a, b)
@[extern "cx_size"] opaque cx.size {α : Type} (a : @& Array α) : Nat
/-- (an entry for C alone) -/
@[extern c "cx_len"] opaque cx.len (s : @& String) : UInt32
@[extern "cx_append"] opaque cx.append (s : String) (t : @& String) : String
@[extern "cx_next"] opaque cx.next (more : UInt64) : IO UInt64
@[extern "cx_fails"] opaque cx.fails (s : @& String) : IO Unit
@[extern "cx_apply"] opaque cx.apply {α : Type} [Nonempty α] (f : Nat → α) (x : Nat) : α
@[extern "cx_calls_back"] opaque cx.callsBack (n : Nat) : Nat
@[extern "cx_down"] opaque cx.down (n acc : UInt64) : UInt64
@[export cx_lean_twice] def cx.twice (n : Nat) : Nat := n * 2 + 1
@[export cx_lean_down] def cx.leanDown (n acc : UInt64) : UInt64 := if n == 0 then acc else cx.down (n - 1) (acc ^^^ n)
def cx.mapped (l : List UInt8) : List UInt8 := l.map (cx.u8 200)
@[noinline] def cx.folded (l : List (UInt64 × UInt32)) : UInt64 := l.foldl (fun h (a, b) => cx.u64 (h ^^^ a) b) 7
/-- (what's computed before `main` changes C's counter) -/
unsafe def cx.firstImpl : UInt64 := (unsafeIO (cx.next 100)).toOption.getD 0
@[implemented_by cx.firstImpl] opaque cx.first : UInt64
"#;

/// Calls of another module's externs: in a function that's inlined, in tail position, in a closure's code, by functions that take one.
const USES: &str = "import Calls
@[inline] def small (a b : UInt8) : UInt8 := cx.u8 a b + 1
@[noinline] def last (a : UInt64) (b : UInt32) : UInt64 := cx.u64 (a + 1) b
def tableOf (n : Nat) : Array Nat := (Array.range n).map fun i => cx.callsBack i
def sorted (a : Array UInt64) : Array UInt64 := a.qsort fun x y => cx.u64 x 1 < cx.u64 y 1
";

const BY_HAND: &str = r#"import Uses
def main (args : List String) : IO UInt32 := do
  let n := args.length + 5
  let (a, c, d) := (n.toUInt8 * 50, n.toUInt32 * 999999999, n.toUInt64 * 0x123456789abcdef)
  IO.println s!"{cx.first} {cx.i8 (-7)} {cx.i64 (-1000)} {cx.u8 a 251} {cx.u64 d c} {cx.again 1 2} {small a 251} {last d c}"
  IO.println s!"{cx.not (n == 5)} {cx.not (n == 6)}"
  let p := cx.pair (toString n) [n]
  IO.println s!"{p} {cx.pair n p.1} {cx.size #[1, 2, 3]} {cx.len "tüte"} {cx.append p.1 "end"} {cx.apply (· + n) 3}"
  IO.println s!"{← cx.next 5} {← cx.next n.toUInt64} {cx.callsBack 10} {cx.callsBack 100000000000000000000}"
  try cx.fails "no" catch e => IO.println s!"caught {e}"
  IO.println s!"{cx.mapped [1, 2, 3, 201]} {cx.folded [(1, 2), (d, c)]} {tableOf 5} {sorted #[3, 0xffffffff00000000, 1, d]}"
  IO.println s!"{cx.down 20000000 1}"
  return 7
"#;

/// A library whose C has another function by the name `cx_add`, and what takes a function there and calls it.
const RENAMES: &str = "@[extern \"cx_add\"] opaque pick (n : UInt32) : UInt32
@[noinline] def through (f : UInt32 → UInt32) (n : UInt32) : UInt32 := f (pick n) + 1
@[noinline] def overAll (f : UInt32 → UInt32) : List UInt32 → List UInt32
  | [] => []
  | x :: l => f (pick x) :: overAll f l
";

/// A module that calls `cx_add` itself, and gives that library's functions one that's known: they mean the other `cx_add`, so no copy of
/// theirs may be made here.
const COPIES: &str = r#"import Renames
@[noinline] def twice (x : UInt32) : UInt32 := x * 2
def main (args : List String) : IO Unit := do
  let n := args.length.toUInt32 + 5
  IO.println s!"{pick n} {through twice n} {overAll twice [1, 2, n]} {through (fun x => x + 1) n}"
"#;

/// Modules whose C is more than declarations and calls: each program's root, what its `lean_exe` has besides, its code, and why slean leaves
/// it to the C compiler.
const LEFT: [(&str, &str, &str, &str); 8] = [
    (
        "HasInline",
        "",
        "@[extern c inline \"#1 + 1\"] def f (n : UInt32) : UInt32 := n + 1",
        "(the extern f is C code)",
    ),
    // (C that its arguments change)
    (
        "HasOption",
        "\n  moreLeancArgs := #[\"-Dcx_add=cx_other\"]",
        "@[extern \"cx_add\"] opaque f (n : UInt32) : UInt32",
        "cx_add is a macro",
    ),
    // a function that `lean.h` defines, and a name that a header behind it has for something else
    (
        "HasLeans",
        "",
        "@[extern \"lean_uint32_add\"] opaque add (n m : UInt32) : UInt32\ndef f (n : UInt32) : UInt32 := add n 3",
        "(the extern add is C code)",
    ),
    (
        "HasHeaders",
        "",
        "@[extern \"memory_order_relaxed\"] opaque f (n : UInt32) : UInt32",
        "memory_order_relaxed",
    ),
    // a function of the C library's, which clang works out where it's called, with another number for "yes" than the library's
    (
        "HasKnown",
        "",
        "@[extern \"isdigit\"] opaque isDigit (n : UInt32) : UInt32\ndef f (n : UInt32) : Bool := isDigit (n + 41) != 0",
        "(the extern isDigit is C code)",
    ),
    // one that's declared with its type parameter, and called without
    (
        "HasErased",
        "",
        "@[extern c \"cx_erased\"] opaque erased {α : Type} (n : Nat) : Nat\ndef f (n : UInt32) : UInt32 := (@erased Nat n.toNat).toUInt32",
        "(the extern erased is C code)",
    ),
    // one name for an extern and for a function that the module defines, and for externs of two types
    (
        "HasExport",
        "",
        "@[extern \"cx_defined\"] opaque f (n : UInt32) : UInt32\n@[export cx_defined] def g (n : UInt32) : UInt32 := n + 5",
        "(g is exported under the name of a C function that an extern has)",
    ),
    (
        "HasTwo",
        "",
        "@[extern \"cx_add\"] opaque f (n : UInt32) : UInt32\n@[extern \"cx_add\"] opaque g (n : UInt64) : UInt64",
        "(`cx_add` is 'uint32_t(uint32_t)' here, and 'uint64_t(uint64_t)' where g is declared)",
    ),
];

/// A type of an argument or a result: in Lean and in C, a value of it that goes by `n` and the number `K`, and what C hashes of one.
struct Type {
    lean: &'static str,
    c: &'static str,
    value: &'static str,
    hashed: &'static str,
    /// The result that C makes of the hash `h`; none for what's no result here.
    result: Option<&'static str>,
}

const TYPES: [Type; 11] = {
    const fn t(
        lean: &'static str,
        c: &'static str,
        value: &'static str,
        hashed: &'static str,
        result: Option<&'static str>,
    ) -> Type {
        Type {
            lean,
            c,
            value,
            hashed,
            result,
        }
    }
    [
        t("UInt8", "uint8_t", "(n * K).toUInt8", "X", Some("h")),
        t("UInt16", "uint16_t", "(n * K).toUInt16", "X", Some("h")),
        t(
            "UInt32",
            "uint32_t",
            "(n * K * K * K).toUInt32",
            "X",
            Some("h"),
        ),
        t("UInt64", "uint64_t", "(n * K ^ 7).toUInt64", "X", Some("h")),
        t("USize", "size_t", "(n * K ^ 7).toUSize", "X", Some("h")),
        t("Bool", "uint8_t", "(n % 2 == K % 2)", "X", Some("h & 1")),
        t(
            "Float",
            "double",
            "((n * K).toFloat / 8)",
            "(X * 8)",
            Some("(double)(h >> 20) / 4"),
        ),
        t(
            "Float32",
            "float",
            "((n * K).toFloat32 / 8)",
            "(X * 8)",
            Some("(float)(h >> 50) / 4"),
        ),
        t(
            "Nat",
            "lean_object *",
            "(n * K)",
            "taken(X)",
            Some("lean_uint64_to_nat(h)"),
        ),
        t(
            "@& String",
            "b_lean_obj_arg",
            "(toString (n * K))",
            "lean_string_cstr(X)[1]",
            None,
        ),
        // (not there in C)
        t("Type", "", "Nat", "", None),
    ]
};

/// `N` functions with arguments and results of random types: their C, the module that declares them and has other modules' code call each in
/// tail position and by a closure, and the program that prints what they give.
fn drawn(r: &mut Random) -> (String, String, String) {
    const N: usize = 48;
    let mut c = String::from(
        "#include <lean/lean.h>\nstatic uint64_t taken(lean_object *n) { uint64_t k = lean_uint64_of_nat(n); lean_dec(n); return k; }\n",
    );
    let mut lean = String::new();
    let mut main = String::from(
        "import Drawn\n@[noinline] def by' {α β : Type} (f : α → β) (x : α) : β := f x\n",
    );
    for i in 0..N {
        let mut takes: Vec<&Type> = (0..1 + r.below(18)).map(|_| r.pick(&TYPES)).collect();
        // (the last one is given by a closure's call)
        if takes[takes.len() - 1].c.is_empty() {
            takes.push(&TYPES[r.below(9)]);
        }
        let gives = &TYPES[r.below(9)];
        let is_io = r.chance(1, 4);
        let (mut of_c, mut of_lean, mut hash, mut values) =
            (Vec::new(), String::new(), String::new(), Vec::new());
        for (k, t) in takes.iter().enumerate() {
            of_lean += &format!(" (x{k} : {})", t.lean);
            values.push(t.value.replace('K', &(3 + r.below(90)).to_string()));
            if !t.c.is_empty() {
                of_c.push(format!("{} x{k}", t.c));
                let hashed = t.hashed.replace('X', &format!("x{k}"));
                hash += &format!("  h = (h ^ (uint64_t){hashed}) * 1099511628211ULL;\n");
            }
        }
        let result = gives.result.unwrap_or("h");
        let (c_type, result, lean_type) = match is_io {
            false => (gives.c, result.to_string(), gives.lean.to_string()),
            true => (
                "lean_object *",
                "lean_io_result_mk_ok(lean_box_uint64(h))".into(),
                "IO UInt64".into(),
            ),
        };
        c += &format!(
            "LEAN_EXPORT {c_type} cx_drawn_{i}({}) {{\n  uint64_t h = 14695981039346656037ULL;\n{hash}  return {result};\n}}\n",
            of_c.join(", ")
        );
        let names: Vec<String> = (0..takes.len()).map(|k| format!("x{k}")).collect();
        lean += &format!(
            "@[extern \"cx_drawn_{i}\"] opaque drawn{i}{of_lean} : {lean_type}\n@[noinline] def last{i}{of_lean} : {lean_type} := drawn{i} {}\n",
            names.join(" ")
        );
        let (last, others) = values.split_last().expect("an argument");
        let calls = [
            format!("drawn{i} {}", values.join(" ")),
            format!("last{i} {}", values.join(" ")),
            format!("by' (drawn{i} {}) {last}", others.join(" ")),
        ];
        main += &format!("def say{i} (n : Nat) : IO Unit := do\n");
        for call in calls {
            main += &match is_io {
                true => format!("  IO.println s!\"{i}: {{← {call}}}\"\n"),
                false => format!("  IO.println s!\"{i}: {{{call}}}\"\n"),
            };
        }
    }
    main += "def main (args : List String) : IO Unit := do\n  let n := args.length + 11\n";
    (0..N).for_each(|i| main += &format!("  say{i} n\n"));
    (c, lean, main)
}

/// What's wrong with the package's programs by `lake`, beside stock Lake's.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    let (c, lean, main) = drawn(&mut Random::new(158));
    let mut lakefile = LAKEFILE.to_string();
    let mut files = vec![
        ("ffi.c".to_string(), C.to_string()),
        ("small.c".into(), SMALL.into()),
        ("drawn.c".into(), c),
        ("Calls.lean".into(), CALLS.into()),
        ("Uses.lean".into(), USES.into()),
        ("ByHand.lean".into(), BY_HAND.into()),
        ("Drawn.lean".into(), lean),
        ("DrawnMain.lean".into(), main),
        ("Renames.lean".into(), RENAMES.into()),
        ("Copies.lean".into(), COPIES.into()),
        ("lean-toolchain".into(), crate::util::TOOLCHAIN_FILE.into()),
    ];
    let mut programs = vec!["byhand", "drawn", "copies"];
    for (root, more, code, _) in LEFT {
        lakefile += &format!("lean_exe {root} where\n  root := `{root}{more}\n");
        let code = format!("{code}\ndef main : IO Unit := IO.println s!\"{{f 7}}\"\n");
        files.push((format!("{root}.lean"), code));
        programs.push(root);
    }
    files.push(("lakefile.lean".into(), lakefile));
    let mut said = Vec::new();
    for (name, env) in [("stock", REFERENCE), ("slean", sysroot)] {
        let dir = scratch.join(name);
        for (file, text) in &files {
            write(&dir.join(file), text)?;
        }
        let built = run_in(
            &dir,
            lake,
            &[&["build", "-v"], &programs[..]].concat(),
            &[env],
        )?;
        let mut ran = Vec::new();
        for p in &programs {
            let p = dir
                .join(".lake/build/bin")
                .join(format!("{p}{}", std::env::consts::EXE_SUFFIX));
            ran.push(match p.is_file() {
                true => {
                    let ran = run_in(&dir, &p, &["one"], &[])?;
                    format!("exit {}, {}{}", ran.code, ran.out, ran.err)
                }
                false => "not made".to_string(),
            });
        }
        said.push((ran, format!("{}{}", built.out, built.err)));
    }
    let [(stocks, stocks_log), (ours, log)] = &said[..] else {
        return Err("two builds".into());
    };
    let mut wrong = Vec::new();
    for ((p, stocks), ours) in programs.iter().zip(stocks).zip(ours) {
        if stocks != ours {
            wrong.push(format!("{p}: {ours}\nby stock Lake: {stocks}"));
        }
    }
    // (so that the comparison is one)
    if stocks[..3].iter().any(|p| p == "not made") {
        return Err(format!("stock Lake makes no program:\n{stocks_log}"));
    }
    for m in ["Calls", "Uses", "ByHand", "Drawn", "DrawnMain", "Copies"] {
        if !log.contains(&format!("{m}: compiled from its IR")) {
            wrong.push(format!("{m} isn't compiled from its IR"));
        }
    }
    for (root, _, _, why) in LEFT {
        let of = format!("{root}: compiled from its C ");
        if !log.lines().any(|l| l.contains(&of) && l.contains(why)) {
            wrong.push(format!(
                "{root} isn't compiled from its C for the reason `{why}`"
            ));
        }
    }
    if !wrong.is_empty() {
        wrong.push(log.clone());
    }
    Ok(wrong)
}
