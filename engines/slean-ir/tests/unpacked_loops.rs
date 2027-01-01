//! spec 048 FR7, FR22: programs whose loops keep their state in variables, or that take fields out of objects or empty slots of arrays, compiled from their IR, against the
//! same programs built from Lean's C: what they print, their exit code and the heartbeats they count.

use slean_base::toolchain::Toolchain;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

/// Runs `cmd`, failing the test with its output unless it succeeds; returns its stderr.
fn run(cmd: &mut Command) -> String {
    let out = cmd.output().unwrap_or_else(|e| panic!("{cmd:?}: {e}"));
    let [stdout, stderr] = [&out.stdout, &out.stderr].map(|o| String::from_utf8_lossy(o));
    assert!(out.status.success(), "{cmd:?} failed:\n{stdout}{stderr}");
    stderr.into_owned()
}

/// Names the directory [`the_object_another_test_asks_for`] works in.
const DIR: &str = "SLEAN_TEST_UNPACKED_LOOPS";

/// The object of `$DIR/Main.olean`, compiled in a process of its own, whose log another test reads.
#[test]
#[ignore = "run by the other tests of this file"]
fn the_object_another_test_asks_for() {
    let dir = PathBuf::from(std::env::var_os(DIR).expect("a directory"));
    let sysroot = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
    slean_ir::abi::load_toolchain(&Toolchain::at(&sysroot)).expect("load libleanshared");
    let search = vec![dir.clone(), sysroot.join("lib").join("lean")];
    let main = slean_ir::name::Name::from_dotted("Main");
    slean_ir::exe_object::module_object(&main, &search, &dir.join("Main.o"), None).unwrap();
}

/// A program built twice: from Lean's C and from its IR.
struct Built {
    dir: PathBuf,
    stock: PathBuf,
    slean: PathBuf,
    /// What slean's compiler said of its functions.
    log: String,
}

impl Drop for Built {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

impl Built {
    /// `src`, which may use the module `Beside` that calls the functions of the C code after it (slean leaves a
    /// module that does to the C compiler); the loops of the functions `unpacked` must be unpacked.
    fn new(tag: &str, src: &str, (beside, c): (&str, &str), unpacked: &[&str]) -> Built {
        let sysroot = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
        let tool = |t: &str| Command::new(sysroot.join("bin").join(t));
        let pid = std::process::id();
        let dir = std::env::temp_dir().join(format!("slean-ir-unpacked-{tag}-{pid}"));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let texts = [
            ("Beside", beside),
            ("Main", &format!("import Beside\n{src}")),
        ];
        for (module, text) in texts {
            let [lean, olean, c] = ["lean", "olean", "c"].map(|e| format!("{module}.{e}"));
            std::fs::write(dir.join(&lean), text).unwrap();
            run(tool("lean")
                .args(["-o", &olean, "-c", &c, &lean])
                .current_dir(&dir)
                .env("LEAN_PATH", &dir));
        }
        std::fs::write(dir.join("own.c"), c).unwrap();
        for (c, o) in [("Beside.c", "Beside.o"), ("own.c", "own.o")] {
            run(tool("leanc")
                .args(["-c", "-O1", "-o", o, c])
                .current_dir(&dir));
        }
        let link = |main: &str, exe: &str| {
            run(slean_test_env::stock_linker(&sysroot, &dir)
                .args(["-O2", "-o", exe, main, "Beside.o", "own.o"])
                .current_dir(&dir));
            dir.join(exe)
        };
        let stock = link("Main.c", "stock");
        let log = run(Command::new(std::env::current_exe().unwrap())
            .args(["--exact", "--ignored", "--nocapture"])
            .arg("the_object_another_test_asks_for")
            .env(DIR, &dir)
            .env("SLEAN_LOG", "jit"));
        let slean = link("Main.o", "slean");
        let built = Built {
            dir,
            stock,
            slean,
            log,
        };
        let loops = built.said("loop: ");
        for f in unpacked {
            let start = format!("{f}: ");
            let found = loops.iter().any(|l| l.starts_with(&start));
            assert!(found, "{f} is not unpacked: {loops:#?}");
        }
        built
    }

    /// The lines of the compiler's log that begin with `what`, without that.
    fn said(&self, what: &str) -> Vec<&str> {
        self.log
            .lines()
            .filter_map(|l| l.strip_prefix(what))
            .collect()
    }

    /// How many fields the function `f` takes out of objects, how many slots it empties, and how many lengths it asks for early; and none may have been refused.
    fn taken(&self, f: &str) -> [usize; 3] {
        let said = self.said("take: ");
        let refused = said.iter().find(|l| l.contains(" refused: "));
        assert_eq!(refused, None);
        let of = |l: &&str| {
            let (name, places) = l.split_once(": ")?;
            let mut n = places.split(", ").zip(["fields", "slots", "lengths"]);
            let mut next = || {
                let (n, what) = n.next()?;
                n.strip_suffix(what)?.trim_end().parse().ok()
            };
            (name == f).then_some([next()?, next()?, next()?])
        };
        said.iter().find_map(of).unwrap_or_default()
    }

    /// Fails unless both programs do the same, given `args`; returns what they print. (A panic's backtrace has
    /// addresses.)
    fn same(&self, args: &[&str]) -> String {
        let [stock, slean] = [&self.stock, &self.slean]
            .map(|exe| outcome(Command::new(exe).args(args).env("LEAN_BACKTRACE", "0")));
        assert_eq!(slean, stock, "{args:?}");
        assert_eq!(stock.0, Some(0), "{stock:?}");
        stock.1
    }
}

/// The exit code, stdout and stderr of a program.
fn outcome(cmd: &mut Command) -> (Option<i32>, String, String) {
    let Output {
        status,
        stdout,
        stderr,
    } = cmd.output().unwrap_or_else(|e| panic!("{cmd:?}: {e}"));
    let [out, err] = [stdout, stderr].map(|o| String::from_utf8_lossy(&o).into_owned());
    (status.code(), out, err)
}

/// The state of [`SPIN`]'s loop.
const STATE: &str = "abbrev S := Nat × (Nat × List Nat)\n";

/// A loop over a cell in a cell, `spin`, and what most tests do with its state.
const SPIN: &str = r#"
/-- From its second round on, the cells of `s` are its own. -/
@[noinline] partial def spin (n : Nat) (s : S) : S :=
  if n == 0 then s else spin (n - 1) (s.1 + n, (s.2.1 + s.1, if s.1 % 3 == 0 then n :: s.2.2 else s.2.2))
def S.show (s : S) : String := s!"{s.1} {s.2.1} {s.2.2}"

/-- `f` and the heartbeats it takes. -/
def count (what : String) (f : Unit → String) : IO Unit := do
  let a ← IO.getNumHeartbeats
  let r := f ()
  if r == "" then IO.println "nothing"
  let b ← IO.getNumHeartbeats
  IO.println s!"{what}: {r} (counted {b - a})"
/-- `f`, where slean counts otherwise than Lean's C, with and without unpacked loops: a closure that captures nothing
is no allocation. -/
def tell (what : String) (f : Unit → String) : IO Unit := IO.println s!"{what}: {f ()}"
"#;

/// spec 048 FR7: loops of many shapes: a state still shared at first, kept by somebody at the end, left on some
/// ways and entered again; numbers in it past 64 bits; fields that are not objects; no cell at all; a panic in
/// the middle of a round, and a question whether something is shared, which must say the same.
#[test]
fn unpacked_loops_run_as_the_c_built_ones() {
    let src = STATE.to_string()
        + SPIN
        + r#"
structure Wide where (n : UInt64) (x : Float) (b : Bool) (i : Nat) (more : Nat × Nat)
@[noinline] partial def wide (n : Nat) (w : Wide) : Wide :=
  if n == 0 then w else
  wide (n - 1) { w with n := w.n * 3 + 1, i := w.i + w.n.toNat, more := (w.more.2, w.more.1 + w.i), b := !w.b }

inductive St where
  | run (a : Nat) (b : Nat × Nat)
  | stop (why : Nat)
/-- Leaves the known state, and comes back to it. -/
@[noinline] partial def machine (n : Nat) (s : St) : St :=
  if n == 0 then s else
  match s with
  | .run a (b, c) => if a % 5 == 4 then machine (n - 1) (.stop (a + b)) else machine (n - 1) (.run (a + 1) (c, b + a))
  | .stop w => machine (n - 1) (.run (w + 1) (w, 2))

/-- Lean's `set!` says when an index is past the end, and goes on. -/
@[noinline] partial def sets (n : Nat) (s : Nat × Array Nat) : Nat × Array Nat :=
  if n == 0 then s else sets (n - 1) (s.1 + n, s.2.set! n s.1)

@[noinline] partial def asks (n : Nat) (s : Nat × Nat) : Nat × Nat :=
  if n == 0 then s else asks (n - 1) (dbgTraceIfShared "shared" (s.1 + n, s.2))

def main (args : List String) : IO Unit := do
  let k := args.length
  count "fresh" fun _ => (spin (40 + k) (k, (0, []))).show
  let s := spin (3 + k) (1, (1, [k]))
  count "shared" fun _ => (spin (20 + k) s).show ++ " " ++ s.show
  count "inner shared" fun _ => (spin (20 + k) (7, s.2)).show ++ " " ++ s.show
  tell "big" fun _ => (spin 9 (2 ^ 64 - 3, (2 ^ 200 + k, []))).show
  let w := wide (30 + k) ⟨k.toUInt64, 0.5, false, 2 ^ 63 - 1, (1, 2)⟩
  count "wide" fun _ => s!"{w.n} {w.x} {w.b} {w.i} {w.more}"
  for n in [0, 1, 2, 7, 23, 24, 25] do
    count s!"machine {n}" fun _ => match machine (n + k) (.run k (1, 1)) with
      | .run a b => s!"{a} {b}" | .stop w => s!"stop {w}"
  tell "a panic" fun _ => s!"{sets 5 (k, #[k, 2, 3])}"
  let p := (s.1, k)
  count "asks" fun _ => s!"{asks 3 p} {asks 2 (k, 5)} {p}"
"#;
    let built = Built::new(
        "shapes",
        &src,
        ("", ""),
        &["spin", "wide", "machine", "sets"],
    );
    let said = built.same(&[]);
    assert_eq!(said.matches(" (counted ").count(), 12, "{said}");
    built.same(&["one", "two"]);
}

/// spec 048 FR8: the proof takes it that a closure does the same in both programs. Closures of a function whose
/// loop is unpacked, in part applied, kept in structures, arrays, references and thunks, called by library
/// functions, by tasks, and by C code: at once, later, and from inside a sort of C's.
#[test]
fn closures_that_call_unpacked_loops_do_as_the_c_built_ones() {
    let c = r#"
#include <lean/lean.h>
void qsort(void *, size_t, size_t, int (*)(const void *, const void *));
extern lean_object* test_spin(lean_object*, lean_object*);
/* spin, called by its exported name */
LEAN_EXPORT lean_obj_res test_direct(lean_obj_arg n, lean_obj_arg s) { return test_spin(n, s); }
/* a closure kept between two calls, given the last result each time */
static lean_object *kept = NULL;
LEAN_EXPORT lean_obj_res test_keep(lean_obj_arg f, lean_obj_arg w) {
  if (kept) lean_dec(kept);
  lean_mark_persistent(f);
  kept = f; return lean_io_result_mk_ok(lean_box(0));
}
LEAN_EXPORT lean_obj_res test_kept(size_t times, lean_obj_arg s, lean_obj_arg w) {
  for (; times; times--) { lean_inc(kept); s = lean_apply_1(kept, s); }
  return lean_io_result_mk_ok(s);
}
/* the numbers of an array in the order a closure of Lean's says, by the C library's sort */
static __thread lean_object *less;
static int order(const void *a, const void *b) {
  lean_object *x = *(lean_object **)a, *y = *(lean_object **)b;
  lean_inc(less); lean_inc(x); lean_inc(y);
  return (int)lean_unbox(lean_apply_2(less, x, y)) - 1;
}
LEAN_EXPORT lean_obj_res test_sort(lean_obj_arg f, lean_obj_arg xs) {
  xs = lean_ensure_exclusive_array(xs);
  less = f;
  qsort(lean_array_cptr(xs), lean_array_size(xs), sizeof(lean_object *), order);
  lean_dec(f);
  return xs;
}
"#;
    let beside = STATE.to_string()
        + r#"
@[extern "test_direct"] opaque directC (n : Nat) (s : S) : S
@[extern "test_keep"] opaque keepC (f : S → S) : IO Unit
@[extern "test_kept"] opaque keptC (times : USize) (s : S) : IO S
@[extern "test_sort"] opaque sortC (f : Nat → Nat → Nat) (xs : Array Nat) : Array Nat
@[noinline] def direct (n : Nat) (s : S) : S := directC n s
@[noinline] def keep (f : S → S) : IO Unit := keepC f
@[noinline] def kept (times : USize) (s : S) : IO S := keptC times s
@[noinline] def sort (f : Nat → Nat → Nat) (xs : Array Nat) : Array Nat := sortC f xs
"#;
    let src = SPIN.to_string()
        + r#"
attribute [export test_spin] spin

structure Step where
  name : String
  run : S → S

@[noinline] def twice (f : S → S) (s : S) : S := f (f s)
@[noinline] def both (f : S → S) (s : S) : String := (f s).show ++ " and " ++ (f s).show ++ " of " ++ s.show
/-- Calls a closure in each round, so its own loop is not unpacked; the closure's is. -/
@[noinline] partial def outer (f : Nat → S → S) (n : Nat) (s : S) : S := if n == 0 then s else outer f (n - 1) (f n s)
def order (k a b : Nat) : Nat :=
  let x := (spin (a % 5 + k) (a, (b, []))).2.1 % 97; let y := (spin (b % 5 + k) (b, (a, []))).2.1 % 97
  if x < y then 0 else if x == y then (if a < b then 0 else if a == b then 1 else 2) else 2

def main (args : List String) : IO Unit := do
  let k := args.length
  let s : S := spin k (1, (2, [k]))
  count "partial" fun _ => both (spin (6 + k)) s
  count "twice" fun _ => (twice (spin 5) (twice (spin (2 + k)) s)).show
  let steps : Array Step := #[⟨"a", spin 4⟩, ⟨"b", twice (spin 3)⟩, ⟨"c", fun s => spin (s.1 % 4) (s.2.1, s.2)⟩]
  count "stored" fun _ => steps.foldl (fun s f => f.run (f.run s)) s |>.show
  count "mapped" fun _ => toString <| (List.range (5 + k)).map fun i => (spin i s).show
  count "outer" fun _ => (outer (fun i s => if i % 2 == 0 then spin i s else twice (spin 2) s) 7 s).show
  tell "sorted" fun _ => toString <| (Array.range (30 + k)).qsort fun a b => order k a b == 0
  let r ← IO.mkRef (spin (1 + k))
  let f ← r.modifyGet fun f => (f, fun s => f (f s))
  count "a reference" fun _ => both f s
  count "a reference, changed" fun _ => both (Thunk.mk fun _ => spin 4).get s
  let t := Thunk.mk fun _ => spin (9 + k) s
  count "a thunk" fun _ => t.get.show ++ t.get.show
  let tasks := (List.range 40).map fun i => Task.spawn fun _ => outer (fun _ => spin (i % 7)) 50 s
  let tasks := tasks.map fun t => t.map (sync := true) fun s => (spin 3 s, s.show)
  IO.println s!"tasks: {(tasks.map fun t => (t.get.1.show, t.get.2)).foldl (fun h x => mixHash h (hash x)) 7}"
  count "called from C" fun _ => both (direct 8) s
  keep (fun s => spin (s.1 % 3 + k) s)
  IO.println s!"kept in C: {(← kept 6 s).show} {s.show}"
  keep (twice (spin 2))
  IO.println s!"kept in C: {(← kept 3 s).show} {s.show}"
  tell "sorted by C" fun _ => toString (sort (order k) (Array.range (40 + k)))
"#;
    let built = Built::new("closures", &src, (&beside, c), &["spin"]);
    let said = built.same(&[]);
    assert!(said.contains("sorted by C: #["), "{said}");
    built.same(&["one"]);
}

/// spec 048 FR7: a loop frees an object of C's whose finalizer runs Lean code, that same loop, while a store of
/// the outer one waits: only the stack can tell, which both take with a little to spare.
#[test]
fn a_finalizer_that_runs_the_loop_sees_nothing_of_it() {
    let c = r#"
#include <lean/lean.h>
int printf(const char *, ...);
int fflush(void *);
extern lean_object* test_ending(lean_object*);
static lean_external_class *cls = NULL;
static void finalize(void *p) {
  lean_object *s = test_ending(lean_usize_to_nat((size_t)p));
  printf("%zu ends: %s\n", (size_t)p, lean_string_cstr(s));
  fflush(NULL);
  lean_dec(s);
}
static void each(void *p, lean_object *f) { lean_dec(f); }
LEAN_EXPORT lean_obj_res test_thing(size_t n, lean_object *w) {
  if (!cls) cls = lean_register_external_class(finalize, each);
  return lean_io_result_mk_ok(lean_alloc_external(cls, (void *)n));
}
"#;
    let beside = r#"
opaque Thing.Pointed : NonemptyType.{0}
def Thing := Thing.Pointed.type
instance : Nonempty Thing := Thing.Pointed.property
@[extern "test_thing"] opaque thingC (n : USize) : IO Thing
@[noinline] def thing (n : USize) : IO Thing := thingC n
"#;
    let src = STATE.to_string()
        + SPIN
        + r#"

/-- Frees one thing in each round, between the reads of its state and the stores into it. -/
@[noinline] partial def drain (xs : List Thing) (s : Nat × (Nat × Nat)) : Nat × (Nat × Nat) :=
  match xs with
  | [] => s
  | _ :: xs => drain xs (s.1 + 1, (s.2.1 + s.1, s.2.2 + s.2.1))

@[export test_ending] def ending (n : Nat) : String :=
  let s := drain [] (n, (1, 2))
  (spin (n % 9) (s.1, (s.2.1, [n]))).show

def main (args : List String) : IO Unit := do
  let xs ← (List.range (20 + args.length)).mapM fun n => thing n.toUSize
  let s := drain xs (args.length, (1, 1))
  IO.println s!"{s}"
"#;
    let built = Built::new("finalizer", &src, (beside, c), &["spin", "drain"]);
    let said = built.same(&[]);
    assert_eq!(said.matches(" ends: ").count(), 20, "{said}");
    built.same(&["one"]);
}

/// The deepest recursion that `exe` survives, to about 1 in 1,000, on a stack of `kib`.
fn deepest(exe: &Path, on: &str, kib: usize) -> usize {
    let survives = |n: usize| {
        let mut cmd = Command::new("sh");
        cmd.args(["-c", &format!("ulimit -s {kib}; exec \"$0\" \"$@\"")])
            .arg(exe)
            .args([on, &n.to_string()])
            .env("LEAN_STACK_SIZE_KB", kib.to_string());
        let (code, out, _) = outcome(&mut cmd);
        assert!(code != Some(0) || out == format!("{}\n", n + 7), "{out}");
        code == Some(0)
    };
    let (mut low, mut high) = (0, 1 << 21);
    assert!(survives(low) && !survives(high), "{}, {on}", exe.display());
    while high - low > 16.max(low >> 12) {
        let middle = low.midpoint(high);
        match survives(middle) {
            true => low = middle,
            false => high = middle,
        }
    }
    low
}

/// spec 048 FR7: a function whose loop is unpacked runs no other code of Lean's and calls itself last only, so
/// that a larger frame of its is on the stack once. A recursion that ends in such a loop goes as deep as one
/// that ends in none, on the program's first thread and on a task's.
#[test]
fn a_deep_recursion_that_ends_in_an_unpacked_loop_goes_as_deep() {
    let src = r#"
@[noinline] partial def last (n : Nat) (s : Nat × (Nat × (Nat × Nat))) : Nat × (Nat × (Nat × Nat)) :=
  if n == 0 then s else last (n - 1) (s.1 + 1, (s.2.2.1 + n, (s.2.2.2 + s.2.1, s.2.1 + s.1)))
@[noinline] def deep : Nat → Nat → Nat
  | 0, k => if k == 0 then (last 7 (k, (1, (2, 3)))).1 else k
  | n + 1, k => deep n k + 1
def main (args : List String) : IO Unit := do
  let n := args[1]!.toNat!
  match args[0]! with
  | "main" => IO.println (deep n 0)
  | "main, no loop" => IO.println (deep n 7)
  | "task" => IO.println (Task.spawn (prio := .dedicated) fun _ => deep n 0).get
  | _ => IO.println (Task.spawn (prio := .dedicated) fun _ => deep n 7).get
"#;
    let built = Built::new("deep", src, ("", ""), &["last"]);
    for on in ["main", "task"] {
        let without = deepest(&built.slean, &format!("{on}, no loop"), 2048);
        let with = deepest(&built.slean, on, 2048);
        assert!(
            with + with / 200 + 64 >= without,
            "{on}: {with} for {without}"
        );
    }
}

/// spec 015 FR124, spec 048 FR22: the program of `tests/lean/adversarial/ir/fields_taken_out.lean` takes the fields out that its functions change and never read again, in
/// those that are to do that and in no other, and prints what it prints where nothing is taken out, linked with stock Lean's runtime, too.
#[test]
fn fields_are_taken_out_where_nobody_reads_them_again() {
    let file = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/lean/adversarial/ir/fields_taken_out.lean");
    let src = std::fs::read_to_string(file).unwrap();
    let built = Built::new("taken", &src, ("", ""), &[]);
    let of = |f: &str| built.taken(f)[0];
    for (f, least) in [("once", 6), ("turns", 4), ("two", 6)] {
        assert!(of(f) >= least, "{f}: {}", built.log);
    }
    for f in ["lent", "back", "rows"] {
        assert_eq!(of(f), 0, "{f}: {}", built.log);
    }
    let said = built.same(&[]);
    assert!(said.contains("a task's: "), "{said}");
    built.same(&["one"]);
}

/// spec 015 FR126, spec 048 FR22: the program of `tests/lean/adversarial/ir/slots_emptied.lean` empties the slots of the rows that its functions change and write back, in those
/// that are to do that and in no other, and prints what it prints where nothing is emptied, linked with stock Lean's runtime, too.
#[test]
fn slots_are_emptied_where_nobody_reads_them_before_they_are_written() {
    let file = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/lean/adversarial/ir/slots_emptied.lean");
    let src = std::fs::read_to_string(file).unwrap();
    let (src, _) = src.split_once("\n#eval ").expect("its `#eval`");
    let built = Built::new("slots", src, ("", ""), &[]);
    let once = [
        "cell",
        "named",
        "bySomebody",
        "byAClosure",
        "onSomeWays._redArg",
        "fromNeighbours._redArg",
        "within._redArg",
        "orNothing",
        "orEmpty",
        "hit",
        "relabel",
        "text",
        "bytes",
        "tree",
        "moved",
        "hashed",
        "fromOther",
        "fails",
    ];
    let twice = ["two", "step"];
    for (f, n) in once
        .map(|f| (f, 1))
        .into_iter()
        .chain(twice.map(|f| (f, 2)))
    {
        assert_eq!(built.taken(f), [0, n, 0], "{f}: {}", built.log);
    }
    for f in [
        "readAgain._redArg",
        "kept",
        "another",
        "lent._redArg",
        "never._redArg",
    ] {
        assert_eq!(built.taken(f), [0, 0, 0], "{f}: {}", built.log);
    }
    let said = built.same(&["all"]);
    assert!(said.contains("a task's: "), "{said}");
    built.same(&["all", "one"]);
    // (past its end nothing is written)
    let past = built.same(&["past"]);
    assert!(past.contains("⟨0 #[] ⟩"), "{past}");
}

/// spec 015 FR127, spec 048 FR22: the program of `tests/lean/adversarial/ir/lengths_early.lean` asks how long an array, a string or the like is before it gives it away, in those of its
/// functions that are to do that and in no other, and prints what it prints where the question comes behind the call, linked with stock Lean's runtime, too.
#[test]
fn lengths_are_asked_for_before_the_array_is_given_away() {
    let file = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/lean/adversarial/ir/lengths_early.lean");
    let src = std::fs::read_to_string(file).unwrap();
    let (src, _) = src.split_once("\n#eval ").expect("its `#eval`");
    let built = Built::new("lengths", src, ("", ""), &[]);
    let expected = [
        ("pushed", 1),
        ("pushedTwo", 2),
        ("pushedTwice", 2),
        ("written", 1),
        ("writtenThere._redArg", 1),
        ("popped", 1),
        ("swapped", 1),
        ("words", 2),
        ("letter", 2),
        ("joined", 1),
        ("bytes", 2),
        ("byteAt", 1),
        ("floats", 1),
        ("between", 1),
        ("onSomeWays", 3),
        ("Names.add", 1),
        ("step", 1),
    ];
    for (f, n) in expected {
        assert_eq!(built.taken(f), [0, 0, n], "{f}: {}", built.log);
    }
    for f in [
        "readAgain",
        "given",
        "bySomebody",
        "toItself",
        "asARow",
        "behindBoth",
        "sizeIfAny",
        "sizeIfAny._redArg",
    ] {
        assert_eq!(built.taken(f), [0, 0, 0], "{f}: {}", built.log);
    }
    let said = built.same(&[]);
    assert!(said.contains("a task's: "), "{said}");
    built.same(&["one"]);
}

/// spec 015 FR130: in the program of `tests/lean/adversarial/ir/fields_change_hands.lean` the fields of objects that go away change hands, in those of its functions that are to do that
/// and in no other, and it prints what Lean's C code prints: also whether anybody else holds what an object has held.
#[test]
fn fields_change_hands_where_their_object_goes_away() {
    let file = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/lean/adversarial/ir/fields_change_hands.lean");
    let src = std::fs::read_to_string(file).unwrap();
    let (src, _) = src.split_once("\n#eval ").expect("its `#eval`");
    let built = Built::new("hands", src, ("", ""), &[]);
    let said = built.said("hands: ");
    // (how many counts go with each release that some go with)
    let of = |f: &str| -> Vec<u32> {
        let its = said.iter().filter_map(|l| l.split_once(": "));
        let its = its.filter(|(name, _)| *name == f);
        let n = |(_, n): (_, &str)| n.strip_suffix(" counts")?.parse().ok();
        its.map(|its| n(its).expect("a number")).collect()
    };
    let expected: [(&str, &[u32]); 20] = [
        ("first", &[1]),
        ("second", &[1]),
        ("both", &[2]),
        ("crossed", &[2]),
        ("oneTwice", &[1]),
        ("oneThrice", &[2]),
        ("onSomeWays", &[2]),
        ("behind", &[2]),
        ("ofMany", &[2]),
        ("withFunction", &[2]),
        ("deeper", &[1, 1]),
        ("inner", &[1]),
        // (its own code is in it once more, spec 048 FR10)
        ("Tree.flat", &[3, 3]),
        // (of two fields one is read before the question whether the list ends there)
        ("lastTwo", &[1, 1]),
        ("main.ofTwoOfThreads", &[2]),
        ("neither", &[]),
        ("sum", &[]),
        ("more", &[]),
        ("apply", &[]),
        ("Tree.build", &[]),
    ];
    for (f, releases) in expected {
        assert_eq!(of(f), releases, "{f}: {said:#?}");
    }
    assert!(!said.iter().any(|l| l.contains(" refused: ")), "{said:#?}");
    built.same(&[]);
    built.same(&["one"]);
}
