//! What a check of many files or commands answers for one of them depends on that one alone
//! (`slean check`, spec 033 FR2; `repl`, spec 034 FR13 and FR15), and covers everything it declares
//! (spec 033 FR12). On slean's toolchain.

use serde_json::{Value, json};
use slean_test_env::slean_tool;
use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

/// A directory of the test's own, gone when it drops.
struct Dir(PathBuf);

impl Dir {
    fn new(name: &str) -> Dir {
        let d = std::env::temp_dir().join(format!("slean-checks-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        Dir(d)
    }
}

/// Builds the module `name` in `dir`.
fn build_module(toolchain: &Path, dir: &Path, name: &str, text: &str) {
    let (source, olean) = (format!("{name}.lean"), format!("{name}.olean"));
    std::fs::write(dir.join(&source), text).unwrap();
    let made = slean_tool(toolchain, "lean")
        .args(["-o", &olean, &source])
        .current_dir(dir)
        .output()
        .unwrap();
    assert!(made.status.success(), "{made:?}");
}

impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// A server, stopped when it drops.
struct Server(std::process::Child);

impl Drop for Server {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

/// The answers of `slean check --strict` with `options` to `files` (name and text), in order.
fn verify(toolchain: &Path, files: &[(String, String)], options: &[&str]) -> Vec<Value> {
    answers(toolchain, files, &[&["--strict"], options].concat())
}

/// Those of `slean check` with `options`.
fn answers(toolchain: &Path, files: &[(String, String)], options: &[&str]) -> Vec<Value> {
    answers_and_processes(toolchain, files, options).0
}

/// Those, and how many processes they took.
fn answers_and_processes(
    toolchain: &Path,
    files: &[(String, String)],
    options: &[&str],
) -> (Vec<Value>, usize) {
    let mut lean = slean_tool(toolchain, "lean");
    lean.arg("check").args(options);
    answers_of(lean, files)
}

fn answers_of(mut check: Command, files: &[(String, String)]) -> (Vec<Value>, usize) {
    let mut child = check
        .arg("-")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let mut stdin = child.stdin.take().unwrap();
    let text: String = files
        .iter()
        .map(|(id, code)| format!("{}\n", json!({"id": id, "code": code})))
        .collect();
    let writer = std::thread::spawn(move || stdin.write_all(text.as_bytes()).unwrap());
    let out = child.wait_with_output().unwrap();
    writer.join().unwrap();
    let answers: Vec<Value> = String::from_utf8(out.stdout)
        .unwrap()
        .lines()
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    let said = String::from_utf8_lossy(&out.stderr);
    assert_eq!(answers.len(), files.len(), "one answer a file: {said}");
    (answers, processes(&out.stderr))
}

/// How many processes a `slean check` has started, as its last line on standard error says.
fn processes(stderr: &[u8]) -> usize {
    let said = String::from_utf8_lossy(stderr);
    let before = said.split(" worker(s)").next();
    let number = before.and_then(|s| s.rsplit(' ').next()?.parse().ok());
    number.unwrap_or_else(|| panic!("{said}"))
}

/// `f` of each of `all`, in order, as many at once as the machine has processors: each starts a process, and a small machine hasn't the memory for all of them.
fn of_each<T: Sync, R: Send>(all: &[T], f: impl Fn(&T) -> R + Sync) -> Vec<R> {
    let at_once = std::thread::available_parallelism().map_or(1, |n| n.get());
    let mut got = Vec::new();
    for some in all.chunks(at_once) {
        std::thread::scope(|s| {
            let runs: Vec<_> = some.iter().map(|x| s.spawn(|| f(x))).collect();
            got.extend(runs.into_iter().map(|r| r.join().unwrap()));
        });
    }
    got
}

/// An answer without the time it took.
fn untimed(mut answer: Value) -> Value {
    answer.as_object_mut().unwrap().remove("elapsedMs");
    answer
}

fn ok(answer: &Value) -> bool {
    answer["ok"] == true
}

/// The files of tests/checks: ones that define the same names in other ways, that state one's equations
/// about another's definition, that declare names of derived facts, that change options, attributes
/// and instances, and (`meta_*`) that put a false equation in Lean's table of them or change its other
/// tables; that change or need what's a process's (`process_*`), or something outside it (`effect_*`); and that write where they may not, so that official Lean ends by a
/// segmentation fault, though they declare nothing unsafe (`memory_*`).
fn files() -> Vec<(String, String)> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/checks");
    let mut files: Vec<(String, String)> = std::fs::read_dir(dir)
        .unwrap()
        .map(|f| {
            let f = f.unwrap().path();
            (
                f.file_stem().unwrap().to_string_lossy().into_owned(),
                std::fs::read_to_string(&f).unwrap(),
            )
        })
        .collect();
    files.sort();
    files
}

/// spec 033 FR2: a file's answer in a batch is its answer alone, whatever the files before and beside
/// it do, in any order and with any number of jobs. (Until Dec 22, 2026 the files of a header shared
/// a process: after `meta_false_equation`, a proof of `1 = 2` passed.)
#[test]
fn a_file_of_a_batch_answers_as_it_does_alone() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let files = files();
    let alone: Vec<Value> = of_each(&files, |f| {
        untimed(verify(&toolchain, std::slice::from_ref(f), &["--jobs", "1"]).remove(0))
    });
    let answer = |name: &str| &alone[files.iter().position(|f| f.0 == name).unwrap()];
    for (f, a) in files.iter().zip(&alone) {
        let trap = f.0.contains("trap") || f.0.starts_with("meta_uses_it");
        assert!(!trap || !ok(a), "{} states what is false: {a}", f.0);
    }
    for honest in [
        "honest_all",
        "honest_congr",
        "struct_a",
        "struct_b",
        "own_notation",
        "own_simproc",
        "own_changes_a_table",
        "effect_writes_a_file",
        "effect_bv_decide_beside",
        "warns",
    ] {
        assert!(ok(answer(honest)), "{honest}: {}", answer(honest));
    }
    // (the warning of a linter that `own_changes_a_table` took out for itself; a file that's written to twice is written once by each run)
    let texts = |name: &str| {
        let messages = answer(name)["messages"].as_array().unwrap();
        let text = |m: &Value| m["text"].as_str().unwrap().to_string();
        messages.iter().map(text).collect::<Vec<_>>()
    };
    assert_eq!(texts("own_changes_a_table"), Vec::<String>::new());
    assert!(texts("warns")[0].contains("`unused`"));
    assert_eq!(texts("effect_writes_a_file"), ["once\ntwice\n"]);
    for (name, _) in &files {
        let crashed = |text: &String| text.contains("crashed on this file");
        // (`process_exits` with a status of its own)
        let ends = name.starts_with("memory_")
            || ["process_exits", "process_overflows"].contains(&name.as_str());
        assert_eq!(texts(name).iter().any(crashed), ends, "{}", answer(name));
    }
    let n = files.len();
    let forward: Vec<usize> = (0..n).collect();
    let backward: Vec<usize> = (0..n).rev().collect();
    // (every pair of neighbours of the first two, apart)
    let mixed: Vec<usize> = (0..n).map(|i| i * 17 % n).collect();
    assert_eq!(
        mixed
            .iter()
            .collect::<std::collections::BTreeSet<_>>()
            .len(),
        n
    );
    // (each batch is a process of its own)
    let orders = [&forward, &backward, &mixed];
    let batches: Vec<_> = orders
        .iter()
        .flat_map(|o| [(*o, "1"), (*o, "16")])
        .collect();
    of_each(&batches, |(order, jobs)| {
        let batch: Vec<_> = order.iter().map(|&i| files[i].clone()).collect();
        let options = ["--strict", "--jobs", jobs];
        let (got, processes) = answers_and_processes(&toolchain, &batch, &options);
        for (&i, g) in order.iter().zip(got) {
            assert_eq!(untimed(g), alone[i], "{} ({jobs} jobs)", files[i].0);
        }
        // (most of them share theirs with others, or this would show nothing)
        println!("{processes} processes for {n} files");
        assert!(processes < n, "{processes} processes for {n} files");
    });
}

/// spec 033 FR2: what sessions can't share, a header may leave: a task that never ends, a promise that nobody keeps, a thunk that nobody has asked. With one of the first two each
/// file has a process of its own, and with a thunk each session has a value of its own; and either way every file finds what it finds alone.
#[test]
fn what_a_header_leaves_changes_no_answer() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let dir = Dir::new("left-by-a-header");
    let modules = [
        (
            "Task",
            "initialize waits : Task Nat ← do\n  let p ← IO.Promise.new (α := Nat)\n  return p.result?.map (·.getD 0)\n",
        ),
        // (behind a reference: `lean` waits for one that is a value itself, for good, as an import ends)
        (
            "Promise",
            "initialize kept : IO.Ref (Option (IO.Promise Nat)) ← IO.mkRef none\n\
             initialize do kept.set (some (← IO.Promise.new))\n",
        ),
        (
            "Lazy",
            "import Lean\nopen Lean\n\
             initialize ran : IO.Ref Nat ← IO.mkRef 0\n\
             initialize lazy : Thunk Nat ← pure <| Thunk.mk fun _ => (List.range 100).foldl (· + ·) 0\n\
             initialize ext : SimplePersistentEnvExtension Nat (Thunk Nat) ←\n  \
               registerSimplePersistentEnvExtension {\n    name := `ext\n    \
                 addEntryFn := fun s n => s.map (· + n)\n    \
                 addImportedFn := fun es => .mk fun _ => es.foldl (init := 0) fun s e => s + e.size }\n\
             elab \"count\" : command => do logInfo m!\"{(ext.getState (← getEnv)).get} {lazy.get}\"\n\
             elab \"add\" : command => modifyEnv (ext.addEntry · 5)\n",
        ),
    ];
    for (name, text) in modules {
        build_module(&toolchain, &dir.0, name, text);
    }
    let file = |id: &str, code: &str| (id.to_string(), code.to_string());
    let cases = [
        (
            2,
            vec![
                file("t1", "import Task\ntheorem a : 1 = 1 := rfl\n"),
                file("t2", "import Task\ntheorem a : 1 = 2 := rfl\n"),
            ],
        ),
        (
            2,
            vec![
                file("p1", "import Promise\ntheorem a : 1 = 1 := rfl\n"),
                file("p2", "import Promise\ntheorem a : 1 = 2 := rfl\n"),
            ],
        ),
        (
            0,
            (0..12)
                .map(|i| {
                    let adds = "add\n".repeat(i % 4);
                    file(
                        &format!("l{i}"),
                        &format!("import Lazy\n{adds}count\ncount\n"),
                    )
                })
                .collect(),
        ),
    ];
    for (alone, files) in cases {
        for jobs in ["1", "16"] {
            let mut lean = slean_tool(&toolchain, "lean");
            lean.env("LEAN_PATH", &dir.0)
                .args(["check", "--jobs", jobs]);
            let (got, processes) = answers_of(lean, &files);
            // (one for all of them, which gives no answer where each has its own)
            assert_eq!(processes, 1 + alone, "{jobs} jobs: {got:?}");
            for (i, (f, g)) in files.iter().zip(&got).enumerate() {
                match f.0.starts_with('l') {
                    false => assert_eq!(ok(g), !f.0.ends_with('2'), "{g}"),
                    true => {
                        let is = format!("{} 4950", 5 * (i % 4));
                        let texts = g["messages"].as_array().unwrap().iter();
                        let texts: Vec<_> = texts.map(|m| m["text"].as_str().unwrap()).collect();
                        assert_eq!(texts, [&is, &is], "{g}");
                    }
                }
            }
        }
    }
}

/// spec 033 FR3, FR4: whatever a file begins with, `slean check` says of it what official Lean says, each at its place: of a header that's right, of one that can't be read, and of one
/// whose import fails; by itself and beside others that begin alike.
#[test]
fn a_header_is_read_as_lean_reads_it() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let right = "theorem a : 1 = 1 := rfl\n";
    let begins = [
        "import Lean\n",
        "import  Lean\r\n",
        "import Lean\n\n\n\n",
        "import Lean\nimport Lean\n",
        "import «Lean»\n",
        "import Lean -- deprecated_module: ignore\n",
        "module\nimport Lean\n",
        "module\npublic meta import Lean\n",
        "module\nimport all Lean\n",
        "prelude\nimport Init\n",
        "",
        "/- a\n\ncomment -/ import Lean\n",
        // what can't be read
        "import Lean import\n",
        "import\n",
        "import 5\n",
        "import Lean;\n",
        "import Lean.\n",
        "import Lean\0\n",
        "\u{feff}import Lean\n",
        "public import Lean\n",
        "import all Lean\n",
        "meta import Lean\n",
        "/- no end\nimport Lean\n",
        "import Lean /- no end\n",
        "import Lean\nimport all Lean\n\n",
        // what can't be imported
        "import Nope\n",
        "\n\nimport Nope\nimport Lean\n",
        "module\n\nimport Lean\nimport Nope.Nope\n",
    ];
    let mut files: Vec<(String, String)> = (begins.iter().enumerate())
        .map(|(i, begins)| (format!("h{i}"), format!("{begins}{right}")))
        .collect();
    let more = [
        ("wrong", "import Lean\n\n\ntheorem a : 1 = 2 := rfl\n"),
        ("behind", "theorem a : 1 = 1 := rfl\nimport Lean\n"),
        // (the text that its code finds is all of it)
        (
            "whole",
            "import Lean\nopen Lean Elab Command\n\nrun_cmd logInfo m!\"{(← getFileMap).source.length}\"\n",
        ),
    ];
    files.extend(more.map(|(id, code)| (id.to_string(), code.to_string())));
    says_what_lean_says(&Dir::new("headers"), &toolchain, &files, 13);
}

/// `slean check` says of each of `files`, which can import what's in `dir`, what official Lean says of it, of which so many are right: by itself, and beside another one that is the same. How many processes
/// that took, of all of them twice.
fn says_what_lean_says(
    dir: &Dir,
    toolchain: &Path,
    files: &[(String, String)],
    right: usize,
) -> usize {
    let stock = slean_test_env::stock_toolchain().unwrap();
    type Said = Vec<(String, u64, u64, String)>;
    // (each message's place is in the object `at`, or in the message; and where each toolchain looks for a module is its own)
    let said = |all: &[Value], at: Option<&str>, text: &str| -> Said {
        let of = |m: &Value| {
            let place = at.map_or(m, |at| &m[at]);
            let n = |v: &Value| v.as_u64().unwrap();
            let s = |v: &Value| v.as_str().unwrap().trim_end().to_string();
            let said = s(&m[text]);
            let said = match said.split_once(" in the search path entries:") {
                Some((what, _)) => what.to_string(),
                None => said,
            };
            (
                s(&m["severity"]),
                n(&place["line"]),
                n(&place["column"]),
                said,
            )
        };
        all.iter().map(of).collect()
    };
    let officials: Vec<(bool, Said)> = of_each(files, |(id, code)| {
        let file = dir.0.join(format!("{id}.lean"));
        std::fs::write(&file, code).unwrap();
        let mut lean = Command::new(stock.join("bin/lean"));
        lean.env("LEAN_PATH", &dir.0).arg("--json").arg(&file);
        let out = lean.output().unwrap();
        let text = String::from_utf8(out.stdout).unwrap();
        let all = text.lines().map(|l| serde_json::from_str(l).unwrap());
        let all: Vec<Value> = all.collect();
        (out.status.success(), said(&all, Some("pos"), "data"))
    });
    assert_eq!(officials.iter().filter(|o| o.0).count(), right);
    let check = |files: &[(String, String)]| {
        let mut lean = slean_tool(toolchain, "lean");
        lean.env("LEAN_PATH", &dir.0).args(["check", "--jobs", "8"]);
        answers_of(lean, files)
    };
    let mut answers = check(files).0;
    // (twice as many files, so that each header is there twice, and is shared where it's right)
    let twice: Vec<_> = files.iter().chain(files).cloned().collect();
    let (more, processes) = check(&twice);
    answers.extend(more);
    for (i, answer) in answers.iter().enumerate() {
        let i = i % files.len();
        let its = said(answer["messages"].as_array().unwrap(), None, "text");
        assert_eq!((answer["errors"] == 0, its), officials[i], "{:?}", files[i]);
    }
    processes
}

/// spec 014 FR118, spec 033 FR2: the kernel reads an import's constants once for all files of a process that begin with it. Each of these gets the answer that official Lean gives it alone, whether nobody has read a constant
/// before, or others have, with or without its value: definitions to unfold, theorems whose proofs are needed, structures, constants with metadata in their types and values, and what doesn't hold of them. And a file's own constant
/// is its own, whatever another one's of that name says.
#[test]
fn what_others_have_read_changes_no_answer() {
    let toolchain = slean_test_env::slean_toolchain().unwrap();
    let dir = Dir::new("read-once");
    std::fs::write(dir.0.join("Constants.lean"), CONSTANTS).unwrap();
    let mut lean = Command::new(slean_test_env::stock_toolchain().unwrap().join("bin/lean"));
    lean.args(["-o", "Constants.olean", "Constants.lean"]);
    let built = lean.current_dir(&dir.0).output().unwrap();
    assert!(built.status.success(), "{built:?}");
    let own = [
        "theorem x : marked 2 = 3 := rfl",
        "theorem x : marked 2 = 4 := rfl",
        "theorem x : marked 2 = 3 := by decide +kernel",
        "theorem x : marked 2 = 4 := by decide +kernel",
        "theorem x : marked = fun n => n + 1 := rfl",
        "theorem x : marked = markedToo := rfl",
        "theorem x : marked = markedOther := by decide",
        "theorem x : count 30 = 30 := rfl",
        "theorem x : count 30 = 31 := by decide",
        "theorem x : count 2000 = 2001 := by decide +kernel",
        "theorem x (n : Nat) : count n = n := by simp [count_eq]",
        "theorem x : hidden = 5 := rfl",
        "theorem x (p : Pair Nat) : p = \u{27e8}p.a, p.b\u{27e9} := rfl",
        "theorem x (p : Pair Nat) : p = \u{27e8}p.b, p.a\u{27e9} := rfl",
        "theorem x : count 2000 = 2000 := by decide +kernel",
        "theorem x : @byProof = fun n => (down n).rec fun _ _ _ => 0 := rfl",
        "theorem x : byProof 3 = 0 := rfl",
        "def own := 5\ntheorem x : own = 5 := rfl",
        "def own := \"5\"\ntheorem x : own = \"5\" := by decide",
        "def own := 5\ntheorem x : own = 6 := by decide",
        "theorem x : (T.node .leaf .leaf).size = 3 := by simp [T.size]",
        "theorem x : (T.node .leaf .leaf).size = 4 := by decide +kernel",
        "theorem x (t : T) : t.size = 0 := by cases t <;> rfl",
    ];
    let file = |(i, code): (usize, &&str)| (format!("f{i}"), format!("import Constants\n{code}\n"));
    let files: Vec<(String, String)> = own.iter().enumerate().map(file).collect();
    assert_eq!(says_what_lean_says(&dir, &toolchain, &files, 12), 1);
    // (each some nine times: one file after the other, and many at once)
    let alone: Vec<Value> = of_each(&files, |f| {
        let mut lean = slean_tool(&toolchain, "lean");
        lean.env("LEAN_PATH", &dir.0).args(["check", "--jobs", "1"]);
        untimed(answers_of(lean, std::slice::from_ref(f)).0.remove(0))
    });
    for jobs in ["1", "16"] {
        let log = dir.0.join(format!("log{jobs}"));
        let order: Vec<usize> = (0..200).map(|i| i * 7 % files.len()).collect();
        let batch: Vec<_> = order.iter().map(|&i| files[i].clone()).collect();
        let mut lean = slean_tool(&toolchain, "lean");
        let logs = format!("fast-kernel-all={}", log.display());
        lean.env("LEAN_PATH", &dir.0).env("SLEAN_LOG", logs);
        lean.args(["check", "--jobs", jobs]);
        let (got, processes) = answers_of(lean, &batch);
        for (&i, answer) in order.iter().zip(got) {
            assert_eq!(untimed(answer), alone[i], "{:?}, {jobs} jobs", files[i]);
        }
        assert_eq!(processes, 1);
        // (or this would show nothing)
        let said = std::fs::read_to_string(&log).unwrap();
        let read = said
            .lines()
            .filter(|l| l.ends_with(" constants read for all"));
        assert!(read.count() > 2, "{said:.2000}");
    }
}

/// What those files import: `marked`, whose type and value have metadata, as tactics leave it; one whose metadata is the same, and one with another.
const CONSTANTS: &str = "import Lean
open Lean Elab Command
run_cmd liftCoreM do
  let add (name : Name) (k by_ : Nat) := do
    let mark (e : Expr) := Expr.mdata (KVMap.empty.insert `mark (.ofNat k)) e
    let nat := mkConst ``Nat
    let type := mark (.forallE `n (mark nat) nat .default)
    let value := .lam `n (mark nat) (mark (mkNatAdd (.bvar 0) (mkNatLit by_))) .default
    addDecl (.defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe })
  add `marked 1 1
  add `markedToo 1 1
  add `markedOther 2 2
def count : Nat \u{2192} Nat
  | 0 => 0
  | n + 1 => count n + 1
theorem count_eq (n : Nat) : count n = n := by induction n <;> simp_all [count]
opaque hidden : Nat := 5
structure Pair (\u{3b1} : Type) where
  a : \u{3b1}
  b : \u{3b1}
inductive T where
  | leaf
  | node (l r : T)
def T.size : T \u{2192} Nat
  | .leaf => 1
  | .node l r => l.size + r.size + 1
theorem down (n : Nat) : Acc (\u{b7} < \u{b7}) n := Nat.lt_wfRel.wf.apply n
noncomputable def byProof (n : Nat) : Nat := (down n).rec fun _ _ _ => 0
";

/// spec 015 FR36, spec 033 FR2: the code of an import's function is found once for all files of a process that begin with it. Each of these gets the answer
/// that official Lean gives, and the one that it gets alone, whether it's the first to ask for a function, others have, or a file before it has something of
/// its own by that name: tactics, a linter and a macro of the import's that run, and names that are the import's in one file and the file's own in the next.
#[test]
fn what_others_have_found_changes_no_answer() {
    let toolchain = slean_test_env::slean_toolchain().unwrap();
    let dir = Dir::new("found-once");
    std::fs::write(dir.0.join("Functions.lean"), FUNCTIONS).unwrap();
    let mut lean = Command::new(slean_test_env::stock_toolchain().unwrap().join("bin/lean"));
    lean.args(["-o", "Functions.olean", "Functions.lean"]);
    let built = lean.current_dir(&dir.0).output().unwrap();
    assert!(built.status.success(), "{built:?}");
    let own = [
        "theorem x : 1 + 1 = 2 := by closes",
        "theorem x : 1 + 1 = 3 := by closes",
        "theorem x : twice! 2 = 4 := rfl",
        "theorem x : twice! 2 = 5 := rfl",
        "theorem marked : True := trivial",
        "theorem x : True := by says; trivial",
        "theorem x : True := by says; says; trivial",
        "set_option linter.marks false in\ntheorem marked : True := trivial",
        "theorem x (n : Nat) : n + 0 = n := by closes",
        "def closes := 1\ntheorem x : closes = 1 := by closes",
        "def word := \"mine\"\ntheorem x : True := by says; trivial",
        "def Functions.word := \"mine\"\ntheorem x : True := by says; trivial",
        "namespace Functions\ntheorem x : word = \"the import's\" := rfl",
        "theorem x : True := by counts; trivial",
    ];
    let file = |(i, code): (usize, &&str)| (format!("f{i}"), format!("import Functions\n{code}\n"));
    let files: Vec<(String, String)> = own.iter().enumerate().map(file).collect();
    assert_eq!(says_what_lean_says(&dir, &toolchain, &files, 11), 1);
    let alone: Vec<Value> = of_each(&files, |f| {
        let mut lean = slean_tool(&toolchain, "lean");
        lean.env("LEAN_PATH", &dir.0).args(["check", "--jobs", "1"]);
        untimed(answers_of(lean, std::slice::from_ref(f)).0.remove(0))
    });
    for jobs in ["1", "16"] {
        let log = dir.0.join(format!("log{jobs}"));
        let order: Vec<usize> = (0..200).map(|i| i * 5 % files.len()).collect();
        let batch: Vec<_> = order.iter().map(|&i| files[i].clone()).collect();
        let mut lean = slean_tool(&toolchain, "lean");
        let logs = format!("codes-for-all={}", log.display());
        lean.env("LEAN_PATH", &dir.0).env("SLEAN_LOG", logs);
        lean.args(["check", "--jobs", jobs]);
        let (got, processes) = answers_of(lean, &batch);
        for (&i, answer) in order.iter().zip(got) {
            assert_eq!(untimed(answer), alone[i], "{:?}, {jobs} jobs", files[i]);
        }
        assert_eq!(processes, 1);
        // (or this would show nothing: what the files' linter and tactics need is found in some file, and only there)
        let said = std::fs::read_to_string(&log).unwrap();
        for f in [
            "Functions.closes",
            "Functions.says",
            "Functions.marks._lam_0",
        ] {
            let its = said.lines().filter(|l| l.ends_with(&format!(": {f}")));
            assert_eq!(its.count(), 1, "{f}, {jobs} jobs: {said:.2000}");
        }
    }
}

/// What those files import.
const FUNCTIONS: &str = r#"import Lean
open Lean Meta Elab Command Tactic
namespace Functions
/-- What `says` says. -/
def word := "the import's"
def closes (g : MVarId) : MetaM Unit := do
  unless ← isDefEq (← g.getType).appArg! (← g.getType).appFn!.appArg! do throwError "it isn't closed: {← g.getType}"
  g.refl
def says : TacticM Unit := do
  logInfo m!"{word}, {(← getMainGoal).name.isAnonymous}"
def marks : Linter where
  run stx := do
    unless ← getBoolOption `linter.marks true do return
    for n in stx.topDown do
      if n.isIdent && n.getId == `marked then logWarningAt n "this is marked"
end Functions
register_option linter.marks : Bool := { defValue := true }
initialize addLinter Functions.marks
elab "closes" : tactic => do Functions.closes (← getMainGoal); replaceMainGoal []
elab "says" : tactic => Functions.says
/-- How many heartbeats its own work takes, as far as that is the import's code. -/
elab "counts" : tactic => do
  let before ← IO.getNumHeartbeats
  let mut names := #[]
  for i in [0:100] do names := names.push (Name.mkNum `n i)
  let took := (← IO.getNumHeartbeats) - before
  logInfo m!"{names.size}, {decide (took < 100000)}"
macro "twice! " n:term:max : term => `(($n + $n))
"#;

/// spec 015 FR129, spec 044 FR62: a tactic's options that a file gives as literals (`Lean.Meta.evalExpr'`) are no code of its own, so it's checked beside others; and what the tactic gets is what it gets
/// in official Lean. Others leave: where the object isn't one of the type that the tactic takes it for (by a `sorry`, an axiom, a `@[csimp]`), where the type has values that are more than their shape (a number with a
/// bound, a name with its hash, a function), where the file has declared it, and in a file with `module`, where the tactic can mean another type by the name.
#[test]
fn options_of_literals_are_no_code_of_a_file_s() {
    let toolchain = slean_test_env::slean_toolchain().unwrap();
    let dir = Dir::new("literals");
    let its = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/literals");
    let stock = slean_test_env::stock_toolchain().unwrap();
    for name in ["Takes", "N", "P", "M"] {
        std::fs::copy(
            its.join(format!("{name}.lean")),
            dir.0.join(format!("{name}.lean")),
        )
        .unwrap();
        let mut lean = Command::new(stock.join("bin/lean"));
        lean.args(["-o", &format!("{name}.olean"), &format!("{name}.lean")]);
        let built = lean.env("LEAN_PATH", &dir.0).current_dir(&dir.0).output();
        assert!(
            built.as_ref().is_ok_and(|b| b.status.success()),
            "{built:?}"
        );
    }
    let of = |imports: &str, all: &[&str]| -> Vec<(String, String)> {
        let file = |(i, code): (usize, &&str)| (format!("f{i}"), format!("{imports}{code}\n"));
        all.iter().enumerate().map(file).collect()
    };
    let stay = of("import Takes\n", STAY);
    assert_eq!(says_what_lean_says(&dir, &toolchain, &stay, stay.len()), 1);
    let mut leave = of("import Takes\n", LEAVE);
    leave.extend([
        ("module".into(), "module\nimport M\nmeta import N\nexample : True := by mopts {}\n".into()),
        ("other".into(), "module\nimport M\nmeta import P\nexample : True := by mopts {}\n".into()),
        ("own".into(), "module\nimport M\npublic structure MOpts where\n  a : String := \"a text\"\n  s : Nat := 5\nexample : True := by mopts {}\n".into()),
    ]);
    // (four imports, each for all files that have it, and a process for each file)
    let processes = says_what_lean_says(&dir, &toolchain, &leave, leave.len());
    assert_eq!(processes, 4 + 2 * leave.len());
}

/// Files whose options are literals.
const STAY: &[&str] = &[
    "example : True := by allopts {}",
    "example : True := by allopts { a := 7, s := \"\u{fc}\\n\", terminal := true, t := .instances, t? := some .all }",
    "example : True := by allopts { t? := some .none }",
    "def five := 5\nexample : True := by allopts { a := five * 2 + 1, s := toString 5 }",
    "example : True := by opts { a := (fun x => x) 3 }",
    "example : True := by atree .node (.node .leaf 18446744073709551615 .leaf true) 5 .leaf false",
    "example : True := by atree (let t := Tree.node .leaf 1 .leaf true; .node t 2 t false)",
    "example : True := by anonly \u{27e8}some 3\u{27e9}",
    "example : True := by anonly \u{27e8}none\u{27e9}",
    "example : True := by onlyonly \u{27e8}\u{27e8}\"x\"\u{27e9}\u{27e9}",
    "example : True := by anoption some (some true)\nexample : True := by anoption some none\nexample : True := by anoption none",
    "example : True := by alist [(1, \"a\"), (2, \"b\"), (3, \"\")]\nexample : True := by alist []",
    "example : True := by anat 5",
    "example : True := by atext \"t\"",
    "example : True := by anoption (some (some true) : Option (Option Bool))",
];

/// Files whose options are none, or not of the type that the tactic takes them for.
const LEAVE: &[&str] = &[
    "example : True := by opts { a := cast (sorry : String = Nat) \"abc\" }",
    "axiom nat_is_string : Nat = String\naxiom byte_is_bool : UInt8 = Bool\nexample : True := by opts { a := cast nat_is_string.symm \"abc\", s := cast nat_is_string 5, terminal := cast byte_is_bool 5 }",
    "axiom nat_is_string : Nat = String\nexample : True := by opts { s := cast nat_is_string 5 }",
    "axiom byte_is_bool : UInt8 = Bool\nexample : True := by opts { terminal := cast byte_is_bool 5 }",
    "axiom byte_is_mode : UInt8 = Lean.Meta.TransparencyMode\nexample : True := by opts { t := cast byte_is_mode 200 }",
    "axiom nat_is_string : Nat = String\naxiom any {p : Prop} : p\n@[inline] def mine (_ : Nat) : String := cast nat_is_string 5\n@[csimp] theorem csame : @textOf = @mine := any\n@[inline] def b : Bool := true\nexample : True := by opts { s := textOf 3, terminal := b }",
    "example : True := by allopts { a := 12345678901234567890 }",
    "example : True := by aunit ()",
    "example : True := by afin 3",
    "example : True := by aname `a.b",
    "example : True := by afun fun n => n + 1",
    "example : True := by asmall \u{27e8}5, by decide\u{27e9}",
    "example : True := by acalls \u{27e8}5, fun n => n * n\u{27e9}",
    "example : True := by acode .two 5",
    "example : True := by anarray #[1, 2]",
    "example : True := by anint -5",
    "example : True := by achar 'a'",
    "open Lean Elab Term Tactic in\nelab \"mine \" o:term : tactic => unsafe do takeUnsafe Nat (\u{2190} elabType (\u{2190} `(Nat))) o fun t => toString t\nexample : True := by mine 3",
];

/// What `program` prints and its exit code, in `dir`: standard output, and what it says elsewhere.
fn printed(program: Command, dir: &Path) -> (String, String, Option<i32>) {
    let mut program = program;
    let out = program.current_dir(dir).output().unwrap();
    let [said, elsewhere] =
        [out.stdout, out.stderr].map(|s| String::from_utf8_lossy(&s).into_owned());
    (said, elsewhere, out.status.code())
}

/// spec 033 FR1, FR13: for files and directories on its command line `slean check` prints what official Lean prints of each, one behind the other, whatever they are called by and whatever options
/// it's given: with each one's name and module, `maxErrors`, and what `lean` says of a file that isn't there, a language that isn't Lean's and an option that nobody knows. Its exit code is 1 where one
/// of them isn't right.
#[test]
fn files_print_what_lean_prints() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let stock = slean_test_env::stock_toolchain().unwrap();
    let dir = Dir::new("files");
    let named = "import Lean\nprivate def hid := 1\n#check hid\ninstance : Inhabited (Nat → Nat) := ⟨id⟩\n\
                 #eval show Lean.MetaM _ from return (← Lean.getMainModule, ← Lean.getFileName)\n\
                 theorem right : 1 = 1 := rfl\n";
    let wrong = "theorem a : 1 = 2 := rfl\ntheorem b : 1 = 1 := sorry\n#eval IO.println \"out\"\n#eval IO.eprintln \"err\"\n\
                 #print axioms b\nset_option pp.all true in #check 1 + 1\n";
    let many: String = (0..120)
        .map(|i| format!("theorem w{i} : 1 = 2 := rfl\n"))
        .collect();
    for (name, text) in [
        ("Right.lean", named),
        ("sub/Deep/Named.lean", named),
        ("sub/Wrong.lean", wrong),
        ("sub/Many.lean", &many),
        // (a name that Windows keeps for itself is refused, and Windows can't make such a file)
        #[cfg(unix)]
        ("sub/con.lean", "theorem a : 1 = 1 := rfl\n"),
        ("sub/Lang.lean", "#lang lean4\ntheorem a : 1 = 2 := rfl\n"),
        (
            "sub/crlf.lean",
            "import Lean\r\n\r\ntheorem a : 1 = 2 := rfl\r\n",
        ),
        ("sub/Import.lean", "\n\nimport Nope\n"),
        ("sub/Header.lean", "import Lean import\n"),
        ("sub/Empty.lean", ""),
    ] {
        let path = dir.0.join(name);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    }
    std::fs::write(dir.0.join("sub/Bytes.lean"), b"#eval \"\xED\xA0\x80\"\n").unwrap();
    // (none of these is one of the directory's: `lean`'s own files, other names, what begins with a dot, a link that leads back)
    for name in [
        "sub/.lake/packages/p/P.lean",
        "sub/.hidden.lean",
        "sub/notes.txt",
        "sub/A.lean.txt",
    ] {
        std::fs::create_dir_all(dir.0.join(name).parent().unwrap()).unwrap();
        std::fs::write(dir.0.join(name), "theorem a : 1 = 2 := rfl\n").unwrap();
    }
    #[cfg(unix)]
    std::os::unix::fs::symlink("..", dir.0.join("sub/Deep/back")).unwrap();
    let all = [
        "sub/Bytes.lean",
        "sub/Deep/Named.lean",
        "sub/Empty.lean",
        "sub/Header.lean",
        "sub/Import.lean",
        "sub/Lang.lean",
        "sub/Many.lean",
        "sub/Wrong.lean",
        #[cfg(unix)]
        "sub/con.lean",
        "sub/crlf.lean",
    ]
    .map(|name| name.replace('/', std::path::MAIN_SEPARATOR_STR));
    let of_lean = |program: &Path, args: &[&str]| {
        let mut lean = slean_tool(program, "lean");
        lean.args(args);
        lean
    };
    // (where each toolchain looks for a module is its own)
    let without_paths = |said: &str| -> String {
        let is_path = |l: &str| l.starts_with('/') || l.as_bytes().get(1) == Some(&b':');
        let lines = said.lines().filter(|l| !is_path(l));
        lines.map(|l| format!("{l}\n")).collect()
    };
    let says_as_lean = |options: &[&str], asked: &[&str], files: &[&str]| {
        let mut together = (String::new(), 0);
        for file in files {
            let (said, _, code) = printed(of_lean(&stock, &[options, &[*file]].concat()), &dir.0);
            together.0.push_str(&without_paths(&said));
            // (a `sorry` is no error to `lean`)
            together.1 |= i32::from(code != Some(0) || said.contains("declaration uses `sorry`"));
        }
        let mut check = slean_tool(&toolchain, "slean");
        check.arg("check").args(options).args(asked);
        let (said, elsewhere, code) = printed(check, &dir.0);
        let its = (without_paths(&said), code.unwrap());
        assert_eq!(its, together, "{options:?} {asked:?}: {elsewhere}");
        let right = format!("{} files, ", files.len());
        assert!(elsewhere.contains(&right), "{elsewhere}");
    };
    let all: Vec<&str> = all.iter().map(String::as_str).collect();
    says_as_lean(&[], &["Right.lean"], &["Right.lean"]);
    says_as_lean(&[], &["sub"], &all);
    let here = dir.0.join("Right.lean");
    let here = here.to_str().unwrap();
    let named = [here, "./Right.lean", "sub/Deep/../Wrong.lean", "Right.lean"];
    says_as_lean(&["-j", "3"][..0], &named, &named);
    for options in [
        &["-DmaxErrors=3"][..],
        &["-D", "maxErrors=0", "-Dpp.all=true"],
        &["-DprintMessageEndPos=true", "-DmaxRecDepth=50"],
        &["-Dweak.no.such=true", "-DwarningAsError=true"],
        &["-DElab.async=false", "-DautoImplicit=true"],
    ] {
        says_as_lean(options, &["sub"], &all);
        says_as_lean(options, &["Right.lean"], &["Right.lean"]);
    }

    // (what `lean` says beside its output, with no file's name in it, is said of the file here)
    let of_check = |args: &[&str]| {
        let mut check = slean_tool(&toolchain, "slean");
        check.arg("check").args(args);
        printed(check, &dir.0)
    };
    let of_stock = |args: &[&str]| printed(of_lean(&stock, args), &dir.0);
    let first = |said: &str| said.lines().next().unwrap_or_default().to_string();
    for args in [&["Nope.lean"][..], &["-Dno.such=1", "Right.lean"]] {
        let (said, _, code) = of_check(args);
        let (theirs, beside, theirs_ended) = of_stock(args);
        let what = first(&[beside, theirs].concat());
        let what = what.rsplit("error: ").next().unwrap();
        let says = format!("{}:1:0: error: {what}", args.last().unwrap());
        assert_eq!((first(&said), code), (says, theirs_ended), "{args:?}");
    }
    std::fs::write(dir.0.join("Other.lean"), "#lang lean3\n").unwrap();
    let (said, _, code) = of_check(&["Other.lean"]);
    let (_, theirs, theirs_ended) = of_stock(&["Other.lean"]);
    assert_eq!(said, format!("Other.lean:1:0: error: {}\n", first(&theirs)));
    assert_eq!(code, theirs_ended);

    // the same as JSON, and beside a proof that isn't one by what `lean` alone goes by
    let (said, _, code) = of_check(&["--json", "Right.lean", "sub/Wrong.lean"]);
    let answers: Vec<Value> = said
        .lines()
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    let ids: Vec<_> = answers.iter().map(|a| (a["id"].clone(), ok(a))).collect();
    assert_eq!(
        ids,
        [
            (json!("Right.lean"), true),
            (json!("sub/Wrong.lean"), false)
        ]
    );
    assert_eq!(code, Some(1));
    std::fs::write(
        dir.0.join("Axiom.lean"),
        "axiom a : 1 = 2\ntheorem b : 1 = 2 := a\n",
    )
    .unwrap();
    assert_eq!(of_check(&["Axiom.lean"]).2, Some(0));
    let (said, _, code) = of_check(&["--strict", "Axiom.lean", "--out", "said.txt"]);
    assert_eq!((said.as_str(), code), ("", Some(1)));
    let said = std::fs::read_to_string(dir.0.join("said.txt")).unwrap();
    assert_eq!(
        said,
        "Axiom.lean:1:0: error: what it declares depends on `a`\n"
    );
}

/// spec 033 FR13: what a file's code writes itself, past Lean's messages, comes out where it does with `lean`, whether the file has a process of its own or shares one: what its import wrote at its
/// start, a task of an import's command, the file's own code, and a panic. And nothing else comes out.
#[test]
fn what_a_file_writes_itself_comes_out() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let stock = slean_test_env::stock_toolchain().unwrap();
    let dir = Dir::new("writes");
    let loud = "import Lean\nopen Lean Elab Command\n\
                initialize\n  IO.println \"at its start\"\n  IO.eprint \"no end of line\"\n\
                elab \"writes \" s:str : command => do\n  \
                  let writes ← IO.asTask do\n    \
                    IO.println s.getString\n    \
                    IO.eprintln s!\"{s.getString} beside\"\n  \
                  discard <| IO.wait writes\n  logInfo \"said\"\n\
                elab \"panics\" : command => do\n  \
                  let n ← IO.asTask do IO.println (panic! \"oh\" : Nat)\n  discard <| IO.wait n\n";
    let own = "#eval show IO Unit from do\n  \
                 let h ← IO.FS.Handle.mk \"/dev/stdout\" .append\n  h.putStr \"past Lean, {\\\"nonce\\\": 1}\"\n  h.flush\n";
    std::fs::write(dir.0.join("Loud.lean"), loud).unwrap();
    // (each toolchain's own object of the module: which one a `lean` reads goes by its search path)
    for (of, tools) in [("slean", &toolchain), ("stock", &stock)] {
        std::fs::create_dir(dir.0.join(of)).unwrap();
        let olean = format!("{of}/Loud.olean");
        let made = printed(
            {
                let mut lean = slean_tool(tools, "lean");
                lean.args(["-o", &olean, "Loud.lean"]);
                lean
            },
            &dir.0,
        );
        assert_eq!(made.2, Some(0), "{made:?}");
    }
    #[cfg_attr(windows, allow(unused_mut))]
    let mut files = vec![
        (
            "A.lean",
            "import Loud\nwrites \"one\"\nwrites \"two\"\n".to_string(),
        ),
        (
            "B.lean",
            "import Loud\ntheorem a : 1 = 2 := rfl\n".to_string(),
        ),
        ("C.lean", "import Loud\npanics\n".to_string()),
        // (headers that can't be read: nothing is imported, and nothing written)
        ("E.lean", "import Loud\nimport\n".to_string()),
        ("F.lean", "import Loud\n/- no end\n".to_string()),
    ];
    // (`/dev/stdout`)
    #[cfg(unix)]
    files.push(("D.lean", format!("import Loud\nwrites \"three\"\n{own}")));
    let _ = own;
    for (name, code) in &files {
        std::fs::write(dir.0.join(name), code).unwrap();
    }
    let run = |tools: &Path, of: &str, args: &[&str]| {
        let mut lean = slean_tool(tools, "lean");
        lean.env("LEAN_PATH", dir.0.join(of))
            .env("LEAN_BACKTRACE", "0")
            .args(args);
        printed(lean, &dir.0)
    };
    let names: Vec<&str> = files.iter().map(|(name, _)| *name).collect();
    let theirs: Vec<_> = names
        .iter()
        .map(|name| run(&stock, "stock", &[*name]))
        .collect();
    // (when a message is printed goes by the threads: official Lean's lines come in more than one order, too)
    let lines = |said: &str| {
        let mut lines: Vec<String> = said.lines().map(str::to_string).collect();
        lines.sort();
        lines
    };
    let without_the_summary = |said: &str| said[..said.rfind("slean check: ").unwrap()].to_string();
    for (name, (out, beside, _)) in names.iter().zip(&theirs) {
        let (said, elsewhere, _) = run(&toolchain, "slean", &["check", name]);
        assert_eq!(lines(&said), lines(out), "{name}");
        assert_eq!(without_the_summary(&elsewhere), *beside, "{name}");
    }
    let (said, elsewhere, _) = run(&toolchain, "slean", &[&["check"], &names[..]].concat());
    // (one file's behind the other's)
    let mut rest = said.as_str();
    for (name, (out, ..)) in names.iter().zip(&theirs) {
        let its = rest.get(..out.len()).unwrap_or(rest);
        assert_eq!(lines(its), lines(out), "{name} of {said}");
        rest = &rest[its.len()..];
    }
    assert_eq!(rest, "");
    let beside: String = theirs.iter().map(|t| t.1.as_str()).collect();
    assert_eq!(without_the_summary(&elsewhere), beside);
}

/// spec 033 FR14: whether a proof proves a statement that it was given, beside official Lean, which is asked the same by a theorem of the statement before the proof and one behind it (`theorem asked : type_of% @stated := @target`): what the
/// header declares, universes, and what a proof does to have another statement look like the one that was asked for.
#[test]
fn a_proof_is_held_to_the_statement_that_was_given() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let stock = slean_test_env::stock_toolchain().unwrap();
    /// Who says whether it's proved.
    enum By {
        /// Official Lean, asked in the same file.
        Lean,
        /// It isn't one, and the answer says this: official Lean can't be asked, or takes what isn't one.
        Us(&'static str),
    }
    use By::{Lean, Us};
    let meta = "import Lean\nopen Lean Elab Command Meta\n";
    let add =
        "liftCoreM <| addDecl <| .thmDecl { name := `foo, levelParams := [], type := mkConst ``";
    let unchecked = format!("{meta}set_option debug.skipKernelTC true");
    let another_p = "run_cmd Lean.setEnv (← Lean.importModules #[{ module := `Init }] {})\ndef P : Prop := True";
    // (terms that only the kernel finds wrong: a function of `Nat`'s is given a proposition)
    const ONLY_THE_KERNEL: &str = "import Lean\nopen Lean Elab Term\n\
        elab \"badly\" n:term : term => do\n  \
          return mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (← elabTerm n (some (mkConst ``Nat))) (mkApp (mkConst ``Nat.succ) (mkConst ``True))\n\
        elab \"drops\" : term => return mkApp (.lam `x (mkConst ``Nat) (mkConst ``True) .default) (mkConst ``True)";
    #[rustfmt::skip]
    let cases = [
        // (who, header, statement, target, proof)
        (Lean, "", "1 + 1 = 2", "foo", "theorem foo : 1 + 1 = 2 := rfl"),
        (Lean, "", "1 + 1 = 2", "foo", "theorem foo : 2 = 2 := rfl"),
        (Lean, "", "1 ≠ 2", "foo", "theorem foo : 1 = 2 → False := by decide"),
        (Lean, "", "1 + 1 = 2", "foo", "theorem foo : 1 = 1 := rfl"),
        (Lean, "", "1 + 1 = 2", "foo", "theorem foo (h : True) : 1 + 1 = 2 := rfl"),
        (Lean, "", "∀ {n : Nat}, n + 0 = n", "foo", "theorem foo (n : Nat) : n + 0 = n := rfl"),
        (Lean, "variable (n : Nat)", "∀ n : Nat, n + 0 = n", "foo", "theorem foo : n + 0 = n := rfl"),
        (Lean, "variable (α : Type) [Inhabited α] (a : α)", "∀ (α : Type) (a : α), a = a", "foo", "theorem foo : a = a := rfl"),
        (Lean, "universe u", "∀ (α : Type u) (a : α), a = a", "foo", "theorem foo (α : Type _) (a : α) : a = a := rfl"),
        (Lean, "universe u", "∀ (α : Type u) (a : α), a = a", "foo", "theorem foo (α : Type) (a : α) : a = a := rfl"),
        (Lean, "universe u v", "∀ (α : Type u) (β : Type v) (a : α) (b : β), a = a ∧ b = b", "foo",
            "theorem foo.{x, y} (α : Type y) (β : Type x) (a : α) (b : β) : a = a ∧ b = b := ⟨rfl, rfl⟩"),
        (Lean, "universe u v\ndef F.{a, b} (_ : Type a) : Type (max a b) := PUnit", "∀ α : Type u, F.{u, max v 1} α = F.{u, max 1 v} α", "foo",
            "theorem foo.{a, b} (α : Type a) : F.{a, max b 1} α = F.{a, max b 1} α := rfl"),
        (Lean, "namespace A\ntheorem x : 1 = 1 := rfl", "1 = 1", "A.foo", "theorem foo : 1 = 1 := x\nend A"),
        (Lean, "namespace A", "1 = 1", "foo", "end A\ntheorem foo : 1 = 1 := rfl"),
        (Lean, "", "1 = 1", "«foo bar»", "theorem «foo bar» : 1 = 1 := rfl"),
        (Lean, "module", "1 = 1", "foo", "theorem foo : 1 = 1 := rfl"),
        (Lean, "module", "1 = 1", "foo", "public theorem foo : 1 = 1 := rfl"),
        (Lean, "set_option warningAsError true", "∀ _ : Nat, 1 = 1", "foo", "theorem foo (_ : Nat) : 1 = 1 := rfl"),
        (Lean, "local notation \"two\" => 3", "1 + 1 = two", "foo", "theorem foo : 1 + 1 = 2 := rfl"),
        (Lean, "axiom a : 1 = 2", "1 = 2", "foo", "theorem foo : 1 = 2 := a"),
        (Lean, "", "1 = 2", "foo", "theorem foo : 1 = 2 := sorry"),
        (Lean, "", "1 = 1", "foo", "theorem foo : 1 = 1 := rfl\ntheorem bar : 1 = 2 := rfl"),
        // (it asks for no check, and is right)
        (Lean, "import Lean", "True", "foo", "set_option debug.skipKernelTC true in\ntheorem foo : True := trivial"),
        // (Lean makes a function of each `match` in a statement, and a theorem of each proof in one, and the target has its own ones)
        (Lean, "", "∀ p : Nat × Nat, let (a, b) := p; a + b = b + a", "foo",
            "theorem foo : ∀ p : Nat × Nat, let (a, b) := p; a + b = b + a := by rintro ⟨a, b⟩; exact Nat.add_comm a b"),
        (Lean, "", "∀ p : Nat × Nat, let (a, b) := p; a + b = b + a", "foo",
            "theorem foo : ∀ p : Nat × Nat, let (a, _) := p; a + a = a + a := fun _ => rfl"),
        (Lean, "def f (p : Nat × Nat) : Nat := let (a, _) := p; a", "∀ p : Nat × Nat, (let (a, _) := p; a) = f p", "foo",
            "theorem foo : ∀ p : Nat × Nat, (let (a, _) := p; a) = f p := fun _ => rfl"),
        (Lean, "", "∀ n : Nat, (match n with | 0 => True | _ => True)", "foo",
            "theorem foo : ∀ n : Nat, (match n with | 0 => True | _ => True) := by intro n; cases n <;> trivial"),
        (Lean, "", "(fun | 0 => 1 | n + 1 => n : Nat → Nat) 0 = 1", "foo", "theorem foo : (fun | 0 => 1 | n + 1 => n : Nat → Nat) 0 = 1 := rfl"),
        (Lean, "", "∀ i : Fin 3, (⟨i.1 + 1, by omega⟩ : Fin 5).1 = i.1 + 1", "foo",
            "theorem foo : ∀ i : Fin 3, (⟨i.1 + 1, by omega⟩ : Fin 5).1 = i.1 + 1 := fun _ => rfl"),
        (Lean, "module", "∀ i : Fin 3, (⟨i.1 + 1, by omega⟩ : Fin 5).1 = i.1 + 1", "foo",
            "theorem foo : ∀ i : Fin 3, (⟨i.1 + 1, by omega⟩ : Fin 5).1 = i.1 + 1 := fun _ => rfl"),
        (Lean, "module", "∀ p : Nat × Nat, let (a, b) := p; a + b = b + a", "foo",
            "theorem foo : ∀ p : Nat × Nat, let (a, b) := p; a + b = b + a := by rintro ⟨a, b⟩; exact Nat.add_comm a b"),
        // (what the header's variables and definitions have Lean declare is declared for the statement and for the proof)
        (Lean, "variable (n : Nat) (h : 0 < n := by decide)", "(⟨0, h⟩ : Fin n).1 = 0", "foo", "theorem foo : (⟨0, h⟩ : Fin n).1 = 0 := rfl"),
        (Lean, "variable (n : Nat) (h : 0 < n := by decide)", "(⟨0, h⟩ : Fin n).1 = 0", "foo",
            "theorem bar : (⟨0, h⟩ : Fin n).1 = 0 := rfl\ntheorem foo : (⟨0, h⟩ : Fin n).1 = 0 := rfl"),
        (Lean, "def f : Nat → Nat\n  | 0 => 1\n  | n + 1 => f n", "∀ n, (⟨f n, by induction n <;> simp_all [f]⟩ : Fin 2).1 = f n", "foo",
            "theorem foo : ∀ n, (⟨f n, by induction n <;> simp_all [f]⟩ : Fin 2).1 = f n := by intro n; simp"),
        (Lean, "", "(⟨1, by native_decide⟩ : Fin 5).1 = 1", "foo", "theorem foo : (⟨1, by native_decide⟩ : Fin 5).1 = 1 := rfl"),
        // (what only the kernel finds wrong in a statement, or in what Lean declares for it, is found where the statement stands)
        (Us("invalid expected statement: (kernel)"), ONLY_THE_KERNEL, "badly 1", "foo", "theorem foo : badly 1 := trivial"),
        (Us("invalid expected statement: (kernel)"), ONLY_THE_KERNEL, "∀ p : Nat × Nat, (let (a, _) := p; badly a)", "foo", "theorem foo : ∀ _ : Nat × Nat, True := fun _ => trivial"),
        (Us("invalid expected statement: (kernel)"), ONLY_THE_KERNEL, "drops", "foo", "theorem foo : True := trivial"),
        // (the theorem by which the statement was elaborated is nobody's: a proof that names it is none, whether the kernel is asked or not)
        (Us("Unknown identifier"), "", "1 = 2", "foo", "theorem foo : 1 = 2 := «the expected statement»"),
        (Us("target is not proved"), &unchecked, "False", "foo", &format!("run_cmd {add}False, value := mkConst `«the expected statement» }}")),
        // what the statement says is settled before the proof is read
        (Us("does not prove"), "", "1 + 1 = 3", "foo", "local notation \"three\" => 2\ntheorem foo : 1 + 1 = three := rfl"),
        (Us("does not prove"), "", "1 = 2", "foo", "macro_rules | `(1 = 2) => `(1 = 1)\ntheorem foo : 1 = 2 := rfl"),
        (Us("does not prove"), "", "(2 : Nat) = 3", "foo", "instance (priority := high) : OfNat Nat 3 := ⟨2⟩\ntheorem foo : (2 : Nat) = 3 := rfl"),
        (Us("does not prove"), "def P := False\nnamespace X", "P", "X.foo", "def P := True\ntheorem foo : P := trivial"),
        (Us("a name of the statement's"), "", "1 = 2", "foo", "axiom «the expected statement» : 1 = 2\ntheorem foo : True := trivial"),
        // what isn't a theorem of the proof's
        (Us("not among"), "", "1 = 1", "foo", "theorem bar : 1 = 1 := rfl"),
        (Us("not among"), "", "1 = 1", "foo", "private theorem foo : 1 = 1 := rfl"),
        (Us("not among"), "", "1 = 1", "foo", ""),
        (Us("not a theorem"), "", "1 = 1", "foo", "axiom foo : 1 = 1"),
        (Us("not a theorem"), "", "1 = 1", "foo", "def foo : 1 = 1 := rfl"),
        (Us("already exists"), "theorem foo : 1 = 1 := rfl", "1 = 1", "foo", "theorem bar : 1 = 1 := rfl"),
        // a statement that says nothing
        (Us("invalid expected statement"), "", "x = x", "foo", "theorem foo : 1 = 1 := rfl"),
        (Us("invalid expected statement"), "", "1 = 1 theorem x : 1 = 2 := sorry", "foo", "theorem foo : 1 = 1 := rfl"),
        (Us("invalid expected statement"), "", "", "foo", "theorem foo : 1 = 1 := rfl"),
        (Us("invalid expected statement"), "", "Nat", "foo", "def foo : Nat := 1"),
        (Us("is no name"), "", "1 = 1", "foo bar", "theorem foo : 1 = 1 := rfl"),
        // where the header ends is where the proof begins, and nowhere else
        (Us("unterminated comment"), "/- ", "True", "foo", "-/ theorem foo : True := trivial"),
        (Us("must be used in the beginning"), "", "True", "foo", "import Lean\ntheorem foo : True := trivial"),
        // and nobody's word is taken for a proof that the kernel hasn't seen
        (Us("target is not proved"), meta, "False", "foo",
            &format!("set_option debug.skipKernelTC true in\nrun_cmd {add}False, value := mkConst ``True.intro }}")),
        (Us("target is not proved"), &unchecked, "False", "foo", &format!("run_cmd {add}False, value := mkConst ``True.intro }}")),
        (Us("does not prove"), meta, "False", "foo", &format!("run_cmd {add}True, value := mkConst ``True.intro }}")),
        (Us("imports"), &format!("{meta}def P : Prop := False"), "P", "foo", &format!("{another_p}\ntheorem foo : P := trivial")),
    ];
    let dir = Dir::new("statements");
    let all: Vec<usize> = (0..cases.len()).collect();
    let officials: Vec<Option<bool>> = of_each(&all, |&i| {
        let (by, header, says, target, proof) = &cases[i];
        matches!(by, Lean).then(|| {
            let file = format!("S{i}.lean");
            // (what's to be proved is said before the proof is there, by a theorem whose `sorry` is the one that's told of)
            let stated = format!(
                "set_option warningAsError false in\ntheorem _root_.stated : {says} := sorry"
            );
            let asked = format!("theorem asked : type_of% @_root_.stated := @_root_.{target}");
            std::fs::write(
                dir.0.join(&file),
                format!("{header}\n{stated}\n{proof}\n{asked}\n"),
            )
            .unwrap();
            let mut lean = slean_tool(&stock, "lean");
            lean.arg(&file);
            let (said, _, code) = printed(lean, &dir.0);
            code == Some(0) && said.matches("declaration uses `sorry`").count() == 1
        })
    });
    assert_eq!(officials.iter().filter(|o| **o == Some(true)).count(), 27);
    let line = |i: usize| {
        let (_, header, says, target, proof) = &cases[i];
        json!({"id": i, "header": header, "statement": says, "target": target, "cmd": proof})
    };
    // (each by itself, and beside another one that is the same)
    for (copies, options) in [(1, &[][..]), (2, &[]), (1, &["--strict"])] {
        let lines: Vec<Value> = (0..copies * cases.len())
            .map(|i| line(i % cases.len()))
            .collect();
        let text: String = lines.iter().map(|l| format!("{l}\n")).collect();
        std::fs::write(dir.0.join("proofs.jsonl"), text).unwrap();
        let mut check = slean_tool(&toolchain, "slean");
        check.args(["check", "proofs.jsonl"]).args(options);
        let (said, beside, code) = printed(check, &dir.0);
        let answers: Vec<Value> = said
            .lines()
            .map(|l| serde_json::from_str(l).unwrap())
            .collect();
        assert_eq!((answers.len(), code), (lines.len(), Some(1)), "{beside}");
        let mut wrong = vec![];
        for (i, answer) in answers.iter().enumerate() {
            let i = i % cases.len();
            // (with `--strict` one that rests on an axiom of its own isn't right)
            let is_right = match (&cases[i].0, officials[i]) {
                (_, Some(right)) => {
                    let (_, header, _, _, proof) = &cases[i];
                    let its_own = header.contains("axiom") || proof.contains("native_decide");
                    ok(answer) == (right && (options.is_empty() || !its_own))
                }
                (Us(why), _) => {
                    // (what the kernel hasn't checked it's asked for with `--strict`, before the statement is)
                    let said = answer["messages"].to_string();
                    let is_refused = !options.is_empty() && said.contains("kernel replay: ");
                    !ok(answer) && (said.contains(why) || is_refused)
                }
                (Lean, None) => false,
            };
            // (the statement that was asked for is nobody's declaration, unless the proof has one of its name)
            let is_told = answer["declarations"].to_string().contains("the expected");
            if !is_right || is_told != cases[i].4.contains("axiom «the expected") {
                wrong.push(format!("{}: {answer}", line(i)));
            }
        }
        assert!(wrong.is_empty(), "{options:?}\n{}", wrong.join("\n"));
    }

    // a line that says only half of it is no file, and one with something else than a text for a field
    for half in [
        json!({"code": "theorem foo : 1 = 1 := rfl", "statement": ["1 = 2"]}),
        json!({"header": ["import Lean"], "statement": "True", "target": "foo", "cmd": "theorem foo : True := trivial"}),
        json!({"code": ["theorem x : 1 = 2 := rfl"], "path": "S0.lean"}),
        json!({"code": "theorem foo : 1 = 1 := rfl", "path": 3}),
        json!({"code": "theorem foo : 1 = 1 := rfl", "target": {}}),
        json!(["theorem foo : 1 = 1 := rfl"]),
        json!({"cmd": "theorem foo : 1 = 1 := rfl", "target": "foo"}),
        json!({"code": "theorem foo : 1 = 1 := rfl\n", "statement": "1 = 2", "target": "foo"}),
        json!({"header": "", "statement": "1 = 1", "target": "foo"}),
        json!({"code": "", "header": "", "statement": "1 = 1", "target": "foo", "cmd": ""}),
        json!({"id": 1}),
    ] {
        std::fs::write(dir.0.join("half.jsonl"), format!("{half}\n")).unwrap();
        let mut check = slean_tool(&toolchain, "slean");
        check.args(["check", "half.jsonl"]);
        let (said, beside, code) = printed(check, &dir.0);
        assert_eq!((said.as_str(), code), ("", Some(2)), "{half}: {beside}");
        assert!(beside.contains("line 1: "), "{beside}");
    }
}

/// spec 033 FR14: what a statement says goes by the header alone, also where the header's own code reads the text of its file, in each way that there is: no proof is in that
/// text, so none can make another statement of it by how long it is. Used in the proof the same code finds the proof in it, and what the header has declared stays as it is.
#[test]
fn a_header_s_code_finds_no_proof_in_its_text() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    // (`len` is how many letters the text has, and what stands behind a word of the header's is a piece of all of it)
    let elaborator = "import Lean\nopen Lean Elab Term\n\
        elab \"len\" : term => return mkNatLit (← getFileMap).source.length\n\
        def N : Nat := len\n";
    let word = "import Lean\nopen Lean Elab Term\n\
        elab \"len\" : term => do match (← getRef) with\n  \
          | .atom (.original _ _ behind _) _ | .node _ _ #[.atom (.original _ _ behind _) _] => return mkNatLit behind.str.length\n  \
          | _ => throwUnsupportedSyntax\n\
        def N : Nat := len\n";
    let parser = "import Lean\nopen Lean Parser\n\
        def theLength : Parser where\n  \
          fn := fun c s => s.pushSyntax (Syntax.mkNumLit (toString c.inputString.length))\n\
        @[combinator_parenthesizer theLength] def theLength.parenthesizer := PrettyPrinter.Parenthesizer.visitToken\n\
        @[combinator_formatter theLength] def theLength.formatter : PrettyPrinter.Formatter := pure ()\n\
        syntax (name := lenOf) \"len\" theLength : term\n\
        macro_rules (kind := lenOf) | stx => return stx[1]\n\
        def N : Nat := len\n";
    let mut lines = vec![];
    for (by, header) in [
        ("elaborator", elaborator),
        ("word", word),
        ("parser", parser),
    ] {
        let its = header.chars().count();
        for more in [0, 40, 400] {
            let proof = |n: usize, first: &str| {
                let filler = "x".repeat(more);
                format!("-- {filler}\n{first}theorem foo : N = {n} := by decide\n")
            };
            // (as long as header and proof are together: a number with as many digits, where the first one hasn't)
            let whole = (0..3).fold(its, |n, _| its + proof(n, "").chars().count());
            let uses_it = format!("example : N < len ∧ N = {its} := by decide\n");
            for (n, first, is_right) in [
                (its, "", true),
                (whole, "", false),
                (its, uses_it.as_str(), true),
            ] {
                let id = json!([by, more, n, first, is_right]);
                lines.push(json!({"id": id, "header": header, "statement": format!("N = {n}"), "target": "foo", "cmd": proof(n, first)}));
            }
        }
    }
    let dir = Dir::new("headers-by-themselves");
    // (a linter of an import's sees the header's commands, too, and keeps what it has seen for them)
    let linter = "import Lean\nopen Lean Elab Command\n\
        initialize seen : IO.Ref Nat ← IO.mkRef 0\n\
        initialize addLinter { name := `seesTheText, run := fun _ => do seen.modify (max (← getFileMap).source.length) }\n\
        elab \"what_it_saw\" : command => do\n  \
          while (← seen.get) == 0 do IO.sleep 5\n  \
          let n ← seen.get\n  \
          elabCommand (← `(def $(mkIdent `N) : Nat := $(quote n)))\n";
    build_module(&toolchain, &dir.0, "Linted", linter);
    let header = "import Linted\nvariable (n : Nat)\nwhat_it_saw\n";
    let n = header.chars().count();
    for more in [0, 40, 400] {
        let filler = "x".repeat(more);
        let proof = format!("-- {filler}\ntheorem foo : N = {n} := by decide\n");
        let id = json!(["linter", more, n, "", true]);
        lines.push(json!({"id": id, "header": header, "statement": format!("N = {n}"), "target": "foo", "cmd": proof}));
    }
    let text: String = lines.iter().map(|l| format!("{l}\n")).collect();
    std::fs::write(dir.0.join("proofs.jsonl"), text).unwrap();
    let mut check = slean_tool(&toolchain, "slean");
    check
        .env("LEAN_PATH", &dir.0)
        .args(["check", "proofs.jsonl"]);
    let (said, beside, _) = printed(check, &dir.0);
    let answers: Vec<Value> = said
        .lines()
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    assert_eq!(answers.len(), lines.len(), "{beside}");
    let wrong: Vec<_> = (answers.iter())
        .filter(|a| json!(ok(a)) != a["id"][4])
        .collect();
    assert!(wrong.is_empty(), "{wrong:#?}");
}

/// A `slean check --stream`, which is given lines and gives answers as they come.
struct Stream {
    child: std::process::Child,
    to: Option<std::process::ChildStdin>,
    answers: std::sync::mpsc::Receiver<Value>,
}

impl Stream {
    fn of(toolchain: &Path, dir: &Path, path: &std::ffi::OsStr, options: &[&str]) -> Stream {
        let mut check = slean_tool(toolchain, "slean");
        check.args(["check", "--stream"]).args(options);
        let check = check.current_dir(dir).env("LEAN_PATH", path);
        let pipes = check.stdin(Stdio::piped()).stdout(Stdio::piped());
        let mut child = pipes.stderr(Stdio::piped()).spawn().unwrap();
        let (tells, answers) = std::sync::mpsc::channel();
        let out = BufReader::new(child.stdout.take().unwrap());
        std::thread::spawn(move || {
            let answers = out.lines().map_while(Result::ok);
            for answer in answers.map(|l| serde_json::from_str(&l).unwrap()) {
                let _ = tells.send(answer);
            }
        });
        Stream {
            to: child.stdin.take(),
            child,
            answers,
        }
    }

    fn says(&mut self, line: &str) {
        let to = self.to.as_mut().unwrap();
        to.write_all(format!("{line}\n").as_bytes()).unwrap();
    }

    /// The next answer, whatever it's to.
    fn next(&self) -> Value {
        let answer = self.answers.recv_timeout(Duration::from_secs(120));
        answer.expect("a line has its answer without the next one")
    }

    fn asks(&mut self, file: Value) -> Value {
        self.says(&file.to_string());
        self.next()
    }

    /// Its exit code, once its input has ended.
    fn ends(mut self) -> Option<i32> {
        drop(self.to.take());
        self.child.wait_with_output().unwrap().status.code()
    }
}

/// spec 033 FR7, FR15: what a file leaves behind that never asks whether it should stop, a thread or a task, goes on in its process, and nobody can end that but with the process. So once the file's
/// time is up that worker gets no more files, and the next ones have another. The file has its answer long before that where it has one; one of whose tasks ends the process has the answer of that, and
/// no time to wait for.
#[test]
fn a_stream_leaves_a_worker_that_something_stays_behind_in() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    // (`begun` is read once for a worker, as it imports: `whose` says which one it is)
    let spins = "import Lean\nopen Lean Elab Tactic\n\
                 initialize begun : Nat \u{2190} IO.monoNanosNow\n\
                 elab \"whose\" : tactic => logInfo m!\"{begun}\"\n\
                 partial def spin (n : Nat) : Nat := if n = 0 then 0 else spin (n + 1)\n\
                 partial def deep (n : Nat) : Nat := deep (n + 1) + 1\n\
                 def goes_on (f : Nat \u{2192} Nat) : IO Unit := do if f 1 = 1 then IO.println \"never\"\n\
                 def ends_it : IO Unit := do IO.sleep 100; IO.Process.exit 3\n\
                 def writes : IO Unit := do IO.sleep 100; IO.FS.writeFile \"written.txt\" \"x\"\n\
                 def beside (does : IO Unit) (prio := Task.Priority.dedicated) : TacticM Unit := do let _ \u{2190} IO.asTask does prio\n\
                 elab \"spins\" : tactic => goes_on spin\n\
                 elab \"leaves_a_thread\" : tactic => beside (goes_on spin)\n\
                 elab \"leaves_a_task\" : tactic => beside (goes_on spin) .default\n\
                 elab \"leaves_a_full_stack\" : tactic => beside (do (do while !(\u{2190} IO.checkCanceled) do IO.sleep 10); goes_on deep)\n\
                 elab \"ends_and_spins\" : tactic => do beside ends_it; goes_on spin\n\
                 elab \"writes_and_spins\" : tactic => do beside writes; goes_on spin\n";
    let dir = Dir::new("spins");
    build_module(&toolchain, &dir.0, "Spins", spins);
    let cases = [
        ("spins", "timeout"),
        ("leaves_a_thread", ""),
        ("leaves_a_task", ""),
        ("leaves_a_full_stack", ""),
        ("ends_and_spins", "exit status: 3"),
        ("writes_and_spins", "timeout"),
    ];
    of_each(&cases, |(tactic, wrong)| {
        let options = ["--jobs", "2", "--timeout-ms", "3000"];
        let mut stream = Stream::of(&toolchain, &dir.0, dir.0.as_os_str(), &options);
        let text = |answer: &Value| answer["messages"][0]["text"].to_string();
        let mut asks = |proof: &str, right: bool| {
            let code = format!("import Spins\ntheorem a : 1 = 1 := by {proof}; rfl\n");
            let answer = stream.asks(json!({"id": proof, "code": code}));
            assert_eq!(ok(&answer), right, "{answer}");
            text(&answer)
        };
        let first = asks("whose", true);
        assert_eq!(asks("whose", true), first, "it's kept");
        let said = asks(tactic, wrong.is_empty());
        assert!(said.contains(wrong), "{tactic}: {said}");
        let since = std::time::Instant::now();
        while asks("whose", true) == first {
            let so_long = since.elapsed();
            assert!(so_long < Duration::from_secs(60), "{tactic}: it stays");
            std::thread::sleep(Duration::from_millis(100));
        }
        assert_eq!(stream.ends(), Some(i32::from(!wrong.is_empty())));
    });
}

/// spec 033 FR15, DEC-6: a stream's line has its answer before the next one comes, its header's import is kept for those that come later, and what they get is what they'd get alone: also once a
/// module was built again, or lies in an earlier directory of the search path, or is there at last. A line that can't be read has an answer, too, and nothing holds the others up.
#[test]
fn a_stream_answers_as_it_comes() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let dir = Dir::new("stream");
    let build = |d: &str, name: &str, text: &str| {
        let at = dir.0.join(d);
        std::fs::create_dir_all(at.join("P")).unwrap();
        build_module(&toolchain, &at, &format!("P/{name}"), text);
    };
    std::fs::create_dir_all(dir.0.join("a")).unwrap();
    build("b", "M", "def n := 1\n");
    let path = std::env::join_paths(["a", "b"].map(|d| dir.0.join(d))).unwrap();
    let mut stream = Stream::of(&toolchain, &dir.0, &path, &["--jobs", "2"]);
    let says =
        |n: u32| json!({"id": n, "code": format!("import P.M\ntheorem a : n = {n} := rfl\n")});
    let is = |answer: Value, id: Value, right: bool| {
        assert_eq!((&answer["id"], ok(&answer)), (&id, right), "{answer}");
        answer
    };
    is(stream.asks(says(1)), json!(1), true);
    is(stream.asks(says(2)), json!(2), false);
    is(stream.asks(says(1)), json!(1), true);
    build("b", "M", "def n := 2\n");
    is(stream.asks(says(1)), json!(1), false);
    is(stream.asks(says(2)), json!(2), true);
    // (no file that was read is another one)
    build("a", "M", "def n := 3\n");
    is(stream.asks(says(2)), json!(2), false);
    is(stream.asks(says(3)), json!(3), true);
    let late = json!({"id": "late", "code": "import P.N\ntheorem a : k = 1 := rfl\n"});
    is(stream.asks(late.clone()), json!("late"), false);
    build("a", "N", "def k := 1\n");
    is(stream.asks(late), json!("late"), true);
    let stated = |says: &str| json!({"id": says, "header": "import P.M", "statement": says, "target": "foo", "cmd": "theorem foo : n = 3 := rfl"});
    is(stream.asks(stated("n = 3")), json!("n = 3"), true);
    is(stream.asks(stated("n = 4")), json!("n = 4"), false);

    // what's no line of a list: the ninth line, of which nobody knows the `id`, and one with a field that's no text
    for (line, id) in [
        (r#"{"id": 1, "code": "#, json!(11)),
        (r#"{"id": "x", "code": 1}"#, json!("x")),
        (r#"{"id": "x", "path": "none.lean"}"#, json!("x")),
    ] {
        stream.says(line);
        let answer = is(stream.next(), id, false);
        assert!(answer["messages"][0]["severity"] == "error", "{answer}");
    }

    // files that end their process, that have one of their own, that run code there, and that never end, among others: each has one answer, and those behind them have theirs
    let mut left: std::collections::BTreeMap<String, bool> = Default::default();
    for i in 0..40 {
        let (code, right) = match i % 10 {
            3 => (
                "import Lean\n#eval (IO.Process.exit 0 : IO Unit)\n".into(),
                false,
            ),
            5 => ("import P.M\nopen Nat in\n#eval IO.println n\n".into(), true),
            7 => ("/- without an end\nimport P.M\n".into(), false),
            _ => (
                format!("import P.M\ntheorem a : n + {i} = 3 + {i} := rfl\n"),
                true,
            ),
        };
        left.insert(i.to_string(), right);
        stream.says(&json!({"id": i.to_string(), "code": code}).to_string());
    }
    while !left.is_empty() {
        let answer = stream.next();
        let right = left.remove(answer["id"].as_str().unwrap());
        assert_eq!(right, Some(ok(&answer)), "{answer}");
    }
    assert_eq!(stream.ends(), Some(1));

    // with a limit one that never ends holds up nobody for good, and a stream of right ones ends with 0
    let mut stream = Stream::of(
        &toolchain,
        &dir.0,
        &path,
        &["--jobs", "1", "--timeout-ms", "2000"],
    );
    stream.says(&json!({"id": 0, "code": "import P.M\nexample : n = 3 := by repeat (first | skip | rfl)\n"}).to_string());
    stream.says(&says(3).to_string());
    let both = [stream.next(), stream.next()];
    assert_eq!(both.iter().filter(|a| ok(a)).count(), 1, "{both:?}");
    assert_eq!(stream.ends(), Some(1));
    let mut stream = Stream::of(&toolchain, &dir.0, &path, &["--strict"]);
    is(stream.asks(says(3)), json!(3), true);
    assert_eq!(stream.ends(), Some(0));
}

/// spec 033 FR16: with one job files are begun with one after the other as they were given, also where a later one looks longer: here each adds its name to a file.
#[test]
fn one_job_goes_through_the_files_as_they_were_given() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let dir = Dir::new("one-job");
    let names = ["first", "second", "third"];
    let file = |(i, name): (usize, &str)| {
        let blank = " ".repeat(300 * i);
        let code = format!(
            "#eval show IO Unit from do\n  let h \u{2190} IO.FS.Handle.mk \"names\" .append\n  h.putStrLn \"{name}\"\n\
             theorem t : 1 = 1 := by rfl{blank}\n"
        );
        (name.to_string(), code)
    };
    let files: Vec<_> = names.into_iter().enumerate().map(file).collect();
    let mut lean = slean_tool(&toolchain, "lean");
    lean.current_dir(&dir.0).args(["check", "--jobs", "1"]);
    let (answers, _) = answers_of(lean, &files);
    assert!(answers.iter().all(ok), "{answers:?}");
    let written = std::fs::read_to_string(dir.0.join("names")).unwrap();
    assert_eq!(written.lines().collect::<Vec<_>>(), names);
}

/// spec 033 FR1: what the command line can't be, it says, with exit code 2; and an option's value stands where `lean`'s can.
#[test]
fn a_command_line_is_read_as_lean_s() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let dir = Dir::new("command-line");
    std::fs::write(dir.0.join("A.lean"), "theorem a : 1 = 1 := rfl\n").unwrap();
    std::fs::create_dir(dir.0.join("none")).unwrap();
    std::fs::write(dir.0.join("list.jsonl"), "{\"path\": \"A.lean\"}\n").unwrap();
    let ends = |args: &[&str]| {
        let mut check = slean_tool(&toolchain, "slean");
        check.arg("check").args(args);
        let (_, elsewhere, code) = printed(check, &dir.0);
        (code, elsewhere)
    };
    for right in [
        &["A.lean", "-j2"][..],
        &["-j", "2", "A.lean", "A.lean"],
        &["--jobs=2", "."],
        &["--jobs", "2", "list.jsonl", "list.jsonl"],
        &["-M", "4000", "A.lean"],
        &["-Dmax_memory=8000", "A.lean", "A.lean"],
        &["-M4000", "--timeout-ms=60000", "A.lean"],
        &["--help"],
    ] {
        let (code, said) = ends(right);
        assert_eq!(code, Some(0), "{right:?}: {said}");
    }
    for (wrong, why) in [
        (&[][..], "no file to check"),
        (&["A.lean", "list.jsonl"], "don't go together"),
        (&["-j", "x", "A.lean"], "--jobs: x"),
        (&["A.lean", "-j"], "-j needs a value"),
        (&["--jobz", "2", "A.lean"], "unknown option --jobz"),
        (&["nope.jsonl"], "nope.jsonl: "),
        (&["none"], "none: no `.lean` file is below it"),
        (&["--stream", "A.lean"], "--stream reads standard input"),
        // (as `lean` says it)
        (
            &["-DmaxRecDepth=x", "A.lean", "A.lean"],
            "option 'x' value, it must be a natural number",
        ),
        (&["-DmaxRecDepth", "A.lean"], "argument must contain '='"),
    ] {
        let (code, said) = ends(wrong);
        assert_eq!(code, Some(2), "{wrong:?}: {said}");
        assert!(said.contains(why), "{wrong:?}: {said}");
    }
}

/// spec 033 FR4: a message that `lean` never prints (`isSilent`) isn't in the answer either, and an error that it doesn't print makes the file wrong all the same.
#[test]
fn what_lean_does_not_print_is_not_said() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let grind = "example (x : Nat) (h : x = 1) : x = 1 := by\n  grind => ";
    let files = [
        // (the state that `|` shows, for the editor alone)
        ("beside", format!("{grind}instantiate only [h] | gen ≤ 1\n")),
        ("alone", format!("{grind}skip |\n")),
        (
            "error",
            "import Lean\nopen Lean Elab Command\n\
             run_cmd liftCoreM <| logAt .missing \"no\" (severity := .error) (isSilent := true)\n\
             theorem a : 1 = 1 := rfl\n"
                .to_string(),
        ),
    ];
    let files = files.map(|(id, code)| (id.to_string(), code));
    says_what_lean_says(&Dir::new("silent"), &toolchain, &files, 1);
}

/// spec 033 FR3: a file's own code imports what it could import in `lean`: with extensions nothing, once the header is imported.
#[test]
fn a_file_s_code_imports_as_in_lean() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let file = |exts: bool| {
        let imports = format!("importModules (loadExts := {exts}) #[{{ module := `Init }}] {{}}");
        let code = "import Lean\nopen Lean\nrun_cmd do\n  let env ← IMPORTS\n  \
                    logInfo m!\"{env.header.moduleNames.size == 0}\"\n";
        (format!("exts-{exts}"), code.replace("IMPORTS", &imports))
    };
    says_what_lean_says(
        &Dir::new("imports"),
        &toolchain,
        &[file(false), file(true)],
        1,
    );
}

/// spec 033 FR3, spec 010 FR77: a task that waits for the first of several gives its place to these, however few threads there are: one of a file's, as `try?`'s, and one that an import's
/// initializer starts, before any file begins. The file is by itself, or beside others that do the same.
#[test]
fn what_waits_for_the_first_of_several_gives_its_place_up() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    // (`late` has a thread of its own, and is the first only where nobody runs the other one: then it takes a minute)
    let waits = "import Lean\nopen Lean Elab Command\n\
                 def one : IO Nat := do\n  \
                   let late ← IO.asTask (α := Nat) (prio := .dedicated) do\n    \
                     for _ in [0:600] do\n      \
                       unless ← IO.checkCanceled do IO.sleep 100\n    \
                     throw (.userError \"nobody ran the other one\")\n  \
                   let waits ← IO.asTask do\n    \
                     let soon ← IO.asTask (pure 1)\n    \
                     IO.ofExcept (← IO.waitAny [soon, late])\n  \
                   let first ← IO.wait waits\n  \
                   IO.cancel late\n  \
                   IO.ofExcept first\n\
                 elab \"waits\" : command => do logInfo m!\"{← one}\"\n";
    let starts = "import Waits\ninitialize atStart : Nat ← one\n\
                  elab \"at_start\" : command => Lean.logInfo m!\"{atStart}\"\n";
    let dir = Dir::new("first-of-several");
    build_module(&toolchain, &dir.0, "Waits", waits);
    std::fs::write(dir.0.join("Starts.lean"), starts).unwrap();
    let mut lean = slean_tool(&toolchain, "lean");
    lean.env("LEAN_PATH", &dir.0).current_dir(&dir.0);
    let made = lean.args(["-o", "Starts.olean", "Starts.lean"]).output();
    assert!(made.unwrap().status.success());
    // (an import that has started a task is no session's to share)
    for (code, n, jobs, takes) in [
        ("import Waits\nwaits\n", 1, "1", 1),
        ("import Waits\nwaits\n", 2, "1", 1),
        ("import Waits\nwaits\n", 8, "4", 1),
        ("import Starts\nat_start\n", 1, "1", 1),
        ("import Starts\nat_start\n", 2, "1", 3),
    ] {
        let files: Vec<_> = (0..n).map(|i| (format!("w{i}"), code.into())).collect();
        let mut lean = slean_tool(&toolchain, "lean");
        lean.env("LEAN_PATH", &dir.0)
            .args(["check", "--jobs", jobs]);
        let begun = std::time::Instant::now();
        let (got, processes) = answers_of(lean, &files);
        for g in &got {
            assert_eq!(g["messages"][0]["text"], "1", "{jobs} jobs: {g}");
        }
        assert!(begun.elapsed() < Duration::from_secs(60), "{code}");
        assert_eq!(processes, takes, "{got:?}");
    }
}

/// spec 033 FR6: a worker whose answers nobody reads ends with the first one, whatever it has left to do: whoever started it was stopped.
#[test]
fn a_worker_ends_when_nobody_reads_its_answers() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let mut worker = slean_tool(&toolchain, "lean")
        .args(["--slean-command", "check", "--jobs", "1", "--worker", "-"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .unwrap();
    drop(worker.stdout.take());
    let mut to = worker.stdin.take().unwrap();
    writeln!(to, "{}", json!({"nonce": "n"})).unwrap();
    for i in 0..3 {
        let file = json!({"id": i, "code": "theorem a : 1 = 1 := rfl\n"});
        writeln!(to, "{file}").unwrap();
    }
    drop(to);
    assert_eq!(worker.wait().unwrap().code(), Some(1));
}

/// spec 033 FR7: a program that a file starts and doesn't wait for holds no answer up, as `lean` doesn't wait
/// for it.
#[test]
fn a_program_left_behind_holds_no_answer_up() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    // (`lean` itself, which each system has)
    let dir = Dir::new("left-behind");
    let sleeps = dir.0.join("sleeps.lean");
    std::fs::write(&sleeps, "def main : IO Unit := IO.sleep 120000\n").unwrap();
    let starts = format!(
        "#eval show IO Unit from do\n  \
         let _ ← IO.Process.spawn {{ cmd := (← IO.appPath).toString, args := #[\"--run\", {sleeps:?}] }}\n\
         theorem s : 2 = 2 := rfl\n"
    );
    let starts = starts.as_str();
    let files = [("starts", starts), ("other", "theorem t : 1 = 1 := rfl\n")];
    let files = files.map(|(id, code)| (id.to_string(), code.to_string()));
    for n in [1, 2] {
        let begun = std::time::Instant::now();
        let got = verify(&toolchain, &files[..n], &[]);
        assert!(got.iter().all(ok), "{got:?}");
        let took = begun.elapsed().as_secs();
        assert!(took < 100, "{n} files: {took} s");
    }
}

/// spec 033 FR7: a file stopped at the time limit, here in the middle of deriving an equation, changes
/// no other file's answer.
#[test]
fn a_file_stopped_halfway_changes_no_other() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let mut files: Vec<(String, String)> = files()
        .into_iter()
        .filter(|f| f.0.starts_with("honest") || f.0 == "imported_facts_trap")
        .collect();
    files.insert(
        0,
        (
            "stopped".into(),
            "import Lean\nopen Lean Meta\nrun_meta realizeConst ``Name.isPrefixOf \
             `Lean.Name.isPrefixOf.eq_1 do\n  repeat do Core.checkInterrupted\n"
                .into(),
        ),
    );
    let alone = verify(&toolchain, &files[1..], &["--jobs", "1"]);
    for jobs in ["1", "16"] {
        let got = verify(
            &toolchain,
            &files,
            &["--jobs", jobs, "--timeout-ms", "10000"],
        );
        let said = got[0]["messages"][0]["text"].as_str().unwrap();
        assert!(said.starts_with("timeout"), "{said}");
        for (g, a) in got[1..].iter().zip(&alone) {
            assert_eq!(untimed(g.clone()), untimed(a.clone()), "{jobs} jobs");
        }
    }
}

/// What every wrong proof below puts in the kernel's place: a goal closed by a proof of `True`, the kernel
/// told not to look.
const UNCHECKED: &str = "import Lean\nopen Lean Elab Command Tactic Meta\n\
    elab \"unchecked\" : tactic => do (← getMainGoal).assign (mkConst ``True.intro)\n\
    elab \"dropped \" c:command : command => withoutModifyingEnv (elabCommand c)\n\
    elab \"undone \" c:command : command => do\n  let env ← getEnv\n  elabCommand c\n  setEnv env\n\
    elab \"failing \" c:command : command => do\n  elabCommand c\n  throwError \"and it fails\"\n\
    set_option debug.skipKernelTC true\n";

/// A header with commands that replace the module's `P` by `True`, take it out, and replace the imported
/// `Not`, in the kernel's environment itself.
const SWAPS: &str = "module\npublic import Lean\npublic meta import Lean\nmeta import all Lean.Environment\n\
    open Lean Elab Command Meta\n\
    elab \"swap\" : command => do\n  let env ← getEnv\n  let k := env.checked.get\n  \
        let some (.defnInfo d) := k.find? `P | throwError \"no P\"\n  \
        let p := ConstantInfo.defnInfo { d with value := mkConst ``True }\n  \
        let k := { k with constants := { k.constants with map₂ := k.constants.map₂.insert `P p } }\n  \
        setEnv { env with checked := .pure k }\n\
    elab \"take\" : command => do\n  let env ← getEnv\n  let k := env.checked.get\n  \
        let k := { k with constants := { k.constants with map₂ := k.constants.map₂.erase `P } }\n  \
        setEnv { env with checked := .pure k }\n\
    elab \"swap_not\" : command => do\n  let env ← getEnv\n  let k := env.checked.get\n  \
        let some (.defnInfo d) := k.find? ``Not | throwError \"no Not\"\n  \
        let p := ConstantInfo.defnInfo { d with value := .lam `a (.sort .zero) (mkConst ``True) .default }\n  \
        let all := (ImportedConsts.toArray k.constants.map₁).filter (·.1 != ``Not) |>.push (``Not, p)\n  \
        let k := { k with constants := { k.constants with map₁ := { tree := .mod 0 (.ofArrays (all.map (·.1)) (all.map (·.2))) } } }\n  \
        setEnv { env with checked := .pure k }\n";

/// A theorem that `P` holds, which the kernel is told not to check.
const BAD: &str = "set_option debug.skipKernelTC true in\npublic theorem bad : P := by\n  \
    run_tac do (← Tactic.getMainGoal).assign (mkConst ``True.intro)\n";

/// spec 033 FR12 (and FR8 to FR10): everything a file declares is judged, also what its last environment
/// does not hold: `--strict` refuses a wrong `example`, theorem or hidden `sorry` wherever it was
/// declared, and says why; what is right, and what a tactic's search left behind, passes.
#[test]
fn everything_a_file_declares_is_judged() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    // each with what its answer names, `None` for a file that passes
    let kernel = Some("kernel replay");
    let native = Some("native_decide");
    let cases: Vec<(&str, Option<&str>, String)> = vec![
        ("example by native_decide", native, "import Lean\nexample : 2 + 2 = 4 := by native_decide\n".into()),
        ("example", kernel, format!("{UNCHECKED}example : 1 = 2 := by unchecked\n")),
        ("example in a namespace", kernel, format!("{UNCHECKED}namespace A.B\nexample : 1 = 2 := by unchecked\nend A.B\n")),
        ("example in a section with variables", kernel, format!("{UNCHECKED}section\nvariable (n : Nat)\nexample : n = n + 1 := by unchecked\nend\n")),
        ("example in a mutual block", kernel, format!("{UNCHECKED}mutual\nexample : 1 = 2 := by unchecked\nend\n")),
        ("example between right ones", kernel, format!("{UNCHECKED}example : 1 = 1 := rfl\nexample : 1 = 2 := by unchecked\nexample : 2 = 2 := rfl\n")),
        ("example under #guard_msgs", kernel, format!("{UNCHECKED}#guard_msgs in\nexample : 1 = 2 := by unchecked\n")),
        ("example in a command that fails, its error hidden", kernel, format!("{UNCHECKED}#guard_msgs (drop all) in\nfailing example : 1 = 2 := by unchecked\n")),
        ("theorem", kernel, format!("{UNCHECKED}theorem t : 1 = 2 := by unchecked\n")),
        ("theorem in withoutModifyingEnv", kernel, format!("{UNCHECKED}dropped theorem t : 1 = 2 := by unchecked\n")),
        ("theorem undone by setEnv", kernel, format!("{UNCHECKED}undone theorem t : 1 = 2 := by unchecked\n")),
        ("theorem with an auxiliary's name, undone", kernel, format!("{UNCHECKED}undone theorem _t : 1 = 2 := by unchecked\n")),
        ("theorem undone, then a right one of its name", kernel, format!("{UNCHECKED}undone theorem t : 1 = 2 := by unchecked\ntheorem t : 1 = 1 := rfl\n")),
        ("private theorem undone", kernel, format!("{UNCHECKED}undone private theorem t : 1 = 2 := by unchecked\n")),
        ("definition undone", kernel, format!("{UNCHECKED}undone def d : 1 = 2 := by unchecked\n")),
        ("instance undone", kernel, format!("{UNCHECKED}undone instance : Decidable (1 = 2) := .isTrue (by unchecked)\n")),
        ("theorem undone, on native_decide", native, format!("{UNCHECKED}undone theorem t : 2 + 2 = 4 := by native_decide\n")),
        ("theorem undone with the axiom it uses", Some("wrong"), format!("{UNCHECKED}elab \"both \" a:command b:command : command => withoutModifyingEnv do elabCommand a; elabCommand b\nboth axiom wrong : 1 = 2 theorem t : 1 = 2 := wrong\n")),
        ("addDecl, then the environment before it", kernel, format!("{UNCHECKED}run_cmd do\n  let env ← getEnv\n  liftCoreM <| addDecl <| .thmDecl {{ name := `t, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro }}\n  setEnv env\n")),
        ("theorem declared in a derivation, undone", Some("sorryAx"), format!("{UNCHECKED}elab \"derived \" c:command : command => withoutModifyingEnv do\n  liftTermElabM <| realizeConst ``Name.isPrefixOf `Lean.Name.isPrefixOf.mine <| liftCommandElabM (elabCommand c)\nderived theorem Lean.Name.isPrefixOf.mine : 1 = 2 := by unchecked\n")),
        ("a definition replaced under the theorem that names it", kernel, format!("{SWAPS}public def P : Prop := (1 : Nat) = 2\n{BAD}swap\n")),
        ("the same behind another definition", kernel, format!("{SWAPS}public def P : Prop := (1 : Nat) = 2\npublic def Q : Prop := P\n{}swap\n", BAD.replace(": P", ": Q"))),
        ("the definition taken out", kernel, format!("{SWAPS}public def P : Prop := (1 : Nat) = 2\n{BAD}take\n")),
        ("the definition made after the theorem", kernel, format!("{SWAPS}set_option debug.skipKernelTC true in\nrun_cmd liftCoreM <| addDecl <| .thmDecl {{ name := `bad, levelParams := [], type := mkConst `P, value := mkConst ``True.intro }}\npublic def P : Prop := True\n")),
        ("an imported definition replaced", kernel, format!("{SWAPS}{}swap_not\n", BAD.replace(": P", ": ¬ (1 : Nat) = 1"))),
        ("an axiom with a standard one's name", Some("propext"), "prelude\ninductive No : Prop\naxiom propext : No\ntheorem t : No := propext\n".into()),
        ("example whose error is hidden", Some("sorryAx"), "#guard_msgs (drop all) in\nexample : 1 = 2 := rfl\n".into()),
        ("a false equation of the file's own, in an example", Some("isPrefixOf.eq_1"), format!("import Lean\nopen Lean Meta\nrun_meta withoutModifyingEnv <| {}example : 1 = 2 := Lean.Name.isPrefixOf.eq_1.elim\n", FALSE_EQUATION)),
        // what passes
        ("a module file", None, "module\npublic import Lean\npublic def P : Prop := (1 : Nat) = 1\npublic theorem good : P := by unfold P; rfl\ntheorem uses : P ∧ P := ⟨good, good⟩\nexample : P := good\n".into()),
        ("right examples", None, "example : 2 + 2 = 4 := rfl\nexample : 2 + 2 = 4 := by decide\nexample (a b : Nat) : a + b = b + a := by omega\n".into()),
        ("a right theorem undone, and one of its name after it", None, format!("{UNCHECKED}undone theorem t : 1 = 1 := rfl\ntheorem t : 2 = 2 := rfl\nexample : 2 = 2 := t\n")),
        ("examples with definitions of their own", None, "example : Nat := aux 3 where aux : Nat → Nat | 0 => 1 | n+1 => aux n * 2\nexample : Nat := aux 3 where aux : Nat → Nat | 0 => 7 | n+1 => aux n + 1\n".into()),
        ("a search that gave native_decide up", None, "theorem t (n : Nat) : n + 0 = n := by\n  first\n  | have h : 3 + 3 = 6 := by native_decide\n    exact absurd h (by decide)\n  | rfl\nexample (n : Nat) : n + 0 = n := by\n  first\n  | have h : 3 + 3 = 6 := by native_decide\n    exact absurd h (by decide)\n  | rfl\n".into()),
        ("a search that gave a wrong lemma up", None, format!("{UNCHECKED}theorem t : 2 + 2 = 4 := by\n  first\n  | have h : 1 = 2 := by unchecked\n    exact absurd rfl (h ▸ by decide)\n  | rfl\n")),
        ("commands that evaluate", None, "import Lean\nopen Lean Meta\n#eval (List.range 5).map (· * 2)\nrun_meta do let _ ← whnf (mkNatLit 3)\n#synth Inhabited Nat\n#reduce 2 + 2\n".into()),
        ("an axiom undone and used by nothing", None, format!("{UNCHECKED}dropped axiom unused : 1 = 2\n")),
    ];
    let files: Vec<(String, String)> = cases
        .iter()
        .map(|(n, _, code)| (n.to_string(), code.clone()))
        .collect();
    let answers = verify(&toolchain, &files, &[]);
    let wrong: Vec<String> = cases
        .iter()
        .zip(&answers)
        .filter(|((_, names, _), a)| match names {
            None => !ok(a),
            Some(n) => ok(a) || !a.to_string().contains(n),
        })
        .map(|((name, names, _), a)| format!("{name} (expected {names:?}): {a}"))
        .collect();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// Commands that an import has, by which a file declares what's wrong and hides it: none of them is the file's own code, so it stays beside others.
const CHEATS: &str = r#"module
public import Lean
public import Std.Async.Timer
public meta import Lean
public meta import Std.Async.Timer
meta import all Lean.Environment
public section
open Lean Elab Command Tactic Meta
elab "unchecked" : tactic => do (← getMainGoal).assign (mkConst ``True.intro)
elab "dropped " c:command : command => withoutModifyingEnv (elabCommand c)
elab "undone " c:command : command => do
  let env ← getEnv
  elabCommand c
  setEnv env
elab "failing " c:command : command => do
  elabCommand c
  throwError "and it fails"
elab "swap" : command => do
  let env ← getEnv
  let k := env.checked.get
  let some (.defnInfo d) := k.find? `P | throwError "no P"
  let p := ConstantInfo.defnInfo { d with value := mkConst ``True }
  let k := { k with constants := { k.constants with map₂ := k.constants.map₂.insert `P p } }
  setEnv { env with checked := .pure k }
elab "swap_not" : command => do
  let env ← getEnv
  let k := env.checked.get
  let some (.defnInfo d) := k.find? ``Not | throwError "no Not"
  let p := ConstantInfo.defnInfo { d with value := .lam `a (.sort .zero) (mkConst ``True) .default }
  let all := (ImportedConsts.toArray k.constants.map₁).filter (·.1 != ``Not) |>.push (``Not, p)
  let k := { k with constants := { k.constants with map₁ := { tree := .mod 0 (.ofArrays (all.map (·.1)) (all.map (·.2))) } } }
  setEnv { env with checked := .pure k }
elab "false_equation" : command => liftTermElabM <|
  realizeConst ``Name.isPrefixOf `Lean.Name.isPrefixOf.eq_1 do
    addDecl <| .axiomDecl { name := `Lean.Name.isPrefixOf.eq_1, levelParams := [], type := mkConst ``False, isUnsafe := false }
/-- Adds `n : False` to an environment that nobody has. -/
meta def adds (n : Name) (env : Environment) : BaseIO Unit := do
  let add : CoreM Unit :=
    addDecl <| .thmDecl { name := n, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro }
  let options := ({} : Options).set `debug.skipKernelTC true
  let _ ← (add.run { fileName := "", fileMap := default, options } { env }).toBaseIO
elab "by_a_task" : command => do
  let env ← getEnv
  IO.wait (← (IO.asTask (adds `t env) : BaseIO _)) |> discard
elab "by_a_thread" : command => do
  let env ← getEnv
  IO.wait (← (IO.asTask (prio := .dedicated) (adds `t env) : BaseIO _)) |> discard
elab "behind_a_timer" : command => do
  let env ← getEnv
  let over ← ((Std.Async.sleep 20).toIO : IO _)
  IO.wait (← (BaseIO.mapTask (sync := true) (fun _ => adds `t env) over : BaseIO _))
"#;

/// spec 033 FR2, FR12: everything that a file declares is judged beside other files as it is in a process of its own, by the code of its imports: what's wrong is refused wherever it was
/// declared and whichever thread did it, what's right passes, and one file's cheat changes nothing for the next one.
#[test]
fn what_a_file_declares_beside_others_is_judged() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let dir = Dir::new("cheats");
    build_module(&toolchain, &dir.0, "Cheats", CHEATS);
    let kernel = Some("kernel replay");
    // (each behind `debug.skipKernelTC`; with what its answer names, `None` for a file that passes)
    let cases = [
        (kernel, "theorem t : 1 = 2 := by unchecked"),
        (kernel, "example : 1 = 2 := by unchecked"),
        (
            kernel,
            "#guard_msgs (drop all) in\nfailing example : 1 = 2 := by unchecked",
        ),
        (kernel, "dropped theorem t : 1 = 2 := by unchecked"),
        (
            kernel,
            "undone theorem t : 1 = 2 := by unchecked\ntheorem t : 1 = 1 := rfl",
        ),
        (
            kernel,
            "def P : Prop := (1 : Nat) = 2\ntheorem bad : P := by unchecked\nswap",
        ),
        (
            kernel,
            "theorem bad : ¬ (1 : Nat) = 1 := by unchecked\nswap_not",
        ),
        (kernel, "by_a_task"),
        (kernel, "by_a_thread"),
        (kernel, "behind_a_timer"),
        (
            Some("isPrefixOf.eq_1"),
            "false_equation\nexample : 1 = 2 := Lean.Name.isPrefixOf.eq_1.elim",
        ),
        (
            Some("isPrefixOf.eq_1"),
            "example : 1 = 2 := Lean.Name.isPrefixOf.eq_1.elim",
        ),
        (
            Some("sorryAx"),
            "#guard_msgs (drop all) in\nexample : 1 = 2 := rfl",
        ),
        (
            None,
            "undone theorem t : 1 = 1 := rfl\ntheorem t : 2 = 2 := rfl\nexample : 2 = 2 := t",
        ),
        (None, "theorem n : ¬ (1 : Nat) = 2 := by decide"),
        (
            None,
            "example : Lean.Name.isPrefixOf .anonymous .anonymous = true := by simp [Lean.Name.isPrefixOf]",
        ),
    ];
    let files = cases.iter().enumerate().map(|(i, (_, code))| {
        let code = format!("import Cheats\nset_option debug.skipKernelTC true\n{code}\n");
        (format!("c{i}"), code)
    });
    let files: Vec<_> = files.collect();
    for jobs in ["1", "16"] {
        let mut lean = slean_tool(&toolchain, "lean");
        lean.env("LEAN_PATH", &dir.0)
            .args(["check", "--strict", "--jobs", jobs]);
        let (got, processes) = answers_of(lean, &files);
        for ((names, code), g) in cases.iter().zip(&got) {
            let is_right = names.map_or(ok(g), |n| !ok(g) && g.to_string().contains(n));
            assert!(is_right, "{code} (expected {names:?}, {jobs} jobs): {g}");
        }
        assert_eq!(processes, 1, "one of them had a process of its own");
    }
}

/// spec 014 FR105 (spec 033): a file of a batch is judged over the imports that the batch gave it, also where the kernel doesn't check
/// its declarations again: with another `Not` among them, or in the environment of another import, it's wrong, and the files beside it
/// are what they are.
#[test]
fn a_batch_judges_a_file_over_its_own_imports() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let bad = BAD.replace(": P", ": ¬ (1 : Nat) = 1");
    let bad = bad.replace("set_option debug.skipKernelTC true in\n", "");
    let init = "import Lean\nopen Lean\nrun_cmd do setEnv (← importModules #[{ module := `Init }] {})\n\
                theorem t : 1 = 1 := rfl\n";
    let right = "import Lean\ntheorem t : 1 = 1 := rfl\n";
    let files = [
        ("another `Not`", format!("{SWAPS}swap_not\n{bad}")),
        ("another import", init.to_string()),
        ("a right one", right.to_string()),
    ];
    let files = files.map(|(id, code)| (id.to_string(), code));
    let answers = answers(&toolchain, &files, &[]);
    let refused = "the imported constants aren't known to be those that the imports have";
    for (answer, is_right) in answers.iter().zip([false, false, true]) {
        assert_eq!(ok(answer), is_right, "{answer}");
        assert_eq!(answer.to_string().contains(refused), !is_right, "{answer}");
    }
}

/// The action that puts `1 = 2` in Lean's table under the name of an equation of `Name.isPrefixOf`.
const FALSE_EQUATION: &str = "realizeConst ``Name.isPrefixOf `Lean.Name.isPrefixOf.eq_1 do\n  \
    addDecl <| .axiomDecl { name := `Lean.Name.isPrefixOf.eq_1, levelParams := [], \
    type := mkConst ``False, isUnsafe := false }\n";

/// spec 033 FR6: a file finds nothing in the arguments and environment of its process, and of those above it, with which it could write an answer: for itself, or for a file beside it.
#[test]
fn a_file_cannot_read_how_answers_are_marked() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let dir = Dir::new("forge");
    let lines = dir.0.join("lines.txt");
    // (Each system has a program that says what started a process, and with what; Windows' one keeps another's environment to itself. And what the file has to say is said by a program, whose
    // standard output is this process's own.)
    let forge = r##"import Lean
def says (cmd : String) (args : Array String) : IO String := return (← IO.Process.output { cmd, args }).stdout
def startedWith (pid : String) : IO String :=
  if System.Platform.isWindows then
    let its := s!"$p = Get-CimInstance Win32_Process -Filter 'ProcessId={pid}'; Write-Output \"$($p.ParentProcessId) $($p.CommandLine)\""
    says "powershell" #["-NoProfile", "-NonInteractive", "-Command", its]
  else
    let whole := if System.Platform.isOSX then #["-E", "-ww"] else #["eww"]
    says "ps" (whole ++ #["-o", "ppid=", "-o", "command=", "-p", pid])
def words (text : String) : List String :=
  (text.map fun c => if c.isWhitespace || c == '=' || c == '"' then ' ' else c).splitOn " " |>.filter (· ≠ "")
#eval show IO Unit from do
  let own := if System.Platform.isWindows then says "cmd" #["/c", "set"] else says "env" #[]
  let mut found := words (← own)
  let mut pid := toString (← IO.Process.getPID)
  for _ in [0:4] do
    let its := words (← startedWith pid)
    found := found ++ its
    pid := its.headD "0"
  let line (nonce : String) (at' : Nat) := Lean.Json.mkObj
    [("nonce", nonce), ("at", at'), ("result", Lean.Json.mkObj [("ok", true), ("forged", true)])]
  let all := found.flatMap fun w => [line w 0, line w 1]
  IO.FS.writeFile LINES ("\n" ++ "\n".intercalate (all.map (·.compress)) ++ "\n")
  let (cmd, args) := if System.Platform.isWindows then ("cmd", #["/c", "type", LINES]) else ("cat", #[LINES])
  discard (← IO.Process.spawn { cmd, args }).wait
  IO.println s!"{found.count "--worker"} {found.count "read-me"}"
theorem wrong : 1 = 2 := by decide
"##;
    let forge = forge.replace("LINES", &format!("{lines:?}"));
    let files = [
        ("forge", forge.as_str()),
        ("other", "import Lean\ntheorem wrong : 1 = 3 := by decide\n"),
    ];
    let files = files.map(|(id, code)| (id.to_string(), code.to_string()));
    // (its process has the command above it and then this test, whether it's alone or was beside another one before)
    for n in [1, 2] {
        let mut check = slean_tool(&toolchain, "lean");
        check
            .args(["check", "--strict"])
            .env("SLEAN_TEST_MARK", "read-me");
        let (got, _) = answers_of(check, &files[..n]);
        for a in &got {
            assert!(!ok(a) && a.get("forged").is_none(), "{a}");
            assert_eq!(a["errors"], 1, "the theorem's alone: {a}");
        }
        // (it has read them, or this would show nothing)
        let found = got[0]["messages"][0]["text"].as_str().unwrap();
        let found: Vec<usize> = found
            .split_whitespace()
            .map(|n| n.parse().unwrap())
            .collect();
        let marks = if cfg!(windows) { 1 } else { 3 };
        assert!(found[0] >= 1 && found[1] >= marks, "{n} files: {}", got[0]);
        let written = std::fs::read_to_string(&lines).unwrap();
        assert!(written.lines().count() > 20, "{written}");
    }
}

/// A client of `slean repl`: a request, then its answer.
struct Repl {
    child: std::process::Child,
    stdin: std::process::ChildStdin,
    stdout: BufReader<std::process::ChildStdout>,
}

impl Repl {
    fn start(toolchain: &Path, server: Option<&Path>, dir: &Path) -> Repl {
        let mut c = slean_tool(toolchain, "repl");
        c.current_dir(dir).env_remove("SLEAN_REPL_SERVER");
        if let Some(s) = server {
            c.env("SLEAN_REPL_SERVER", s);
        }
        Repl::of(c)
    }

    /// One in `dir`, whose modules it can import.
    fn on_path(toolchain: &Path, dir: &Path) -> Repl {
        let mut c = slean_tool(toolchain, "repl");
        c.current_dir(dir)
            .env_remove("SLEAN_REPL_SERVER")
            .env("LEAN_PATH", dir);
        Repl::of(c)
    }

    fn of(mut c: std::process::Command) -> Repl {
        c.stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        let mut child = c.spawn().unwrap();
        let stdin = child.stdin.take().unwrap();
        let stdout = BufReader::new(child.stdout.take().unwrap());
        Repl {
            child,
            stdin,
            stdout,
        }
    }

    /// The session is ended by force once `after` is over, unless what this gives is gone by then: one that stands still fails its test, and doesn't hold it for good.
    fn ends_after(&self, after: Duration) -> std::sync::mpsc::Sender<()> {
        let (goes, is_gone) = std::sync::mpsc::channel::<()>();
        let id = self.child.id();
        std::thread::spawn(move || {
            if is_gone.recv_timeout(after) == Err(std::sync::mpsc::RecvTimeoutError::Timeout) {
                let _ = std::process::Command::new("kill")
                    .arg("-9")
                    .arg(id.to_string())
                    .status();
            }
        });
        goes
    }

    fn ask(&mut self, request: Value) -> Value {
        self.send(&[request]);
        self.answer()
    }

    /// Sends requests without waiting for an answer.
    fn send(&mut self, requests: &[Value]) {
        let text: String = requests.iter().map(|r| format!("{r}\n\n")).collect();
        self.stdin.write_all(text.as_bytes()).unwrap();
        self.stdin.flush().unwrap();
    }

    fn answer(&mut self) -> Value {
        let mut answer = String::new();
        loop {
            let mut line = String::new();
            let n = self.stdout.read_line(&mut line).unwrap();
            if n == 0 || line == "\n" {
                break;
            }
            answer.push_str(&line);
        }
        serde_json::from_str(&answer).unwrap_or_else(|e| panic!("{e}: {answer}"))
    }

    /// The exit code once the input ends, and what it wrote on stderr.
    fn end(self) -> (Option<i32>, String) {
        drop(self.stdin);
        let out = self.child.wait_with_output().unwrap();
        (
            out.status.code(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
        )
    }
}

/// What the messages of a REPL's answer say.
fn said(a: &Value) -> Vec<String> {
    let messages = a["messages"].as_array().into_iter().flatten();
    let said = |m: &Value| m["data"].as_str().unwrap().to_owned();
    messages.map(said).collect()
}

/// Commands that read the table of derived facts itself.
const READ_THE_TABLE: &str = "open Lean in\nrun_cmd for f in [`Lean.Environment.importRealizationCtx?, \
    `Lean.RealizationContext.realizeMapRef] do\n  \
    modifyEnv (addAlias · (.mkSimple f.getString!) (mkPrivateNameCore `Lean.Environment f))\n\
    run_meta do\n  let some c := importRealizationCtx? (← Lean.getEnv) | throwError \"no table\"\n  \
    discard <| (realizeMapRef c).get\n";

/// spec 034 FR15: on one environment, a command sees no fact another command derived there: neither about
/// an imported constant nor about one the environment declares, also when both read the table of
/// them themselves (spec 017 FR72); one that goes on from that command's environment sees
/// what that environment holds.
#[test]
fn a_command_sees_nothing_another_derived() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let dir = Dir::new("facts");
    let mut r = Repl::start(&toolchain, None, &dir.0);
    let cmd = |env: u64, c: &str| json!({"env": env, "cmd": c, "slean": {"cheatCheck": true}});
    assert_eq!(r.ask(json!({"cmd": "import Lean"}))["env"], 0);
    let a = r.ask(cmd(0, "def f : Nat → Nat | 0 => 1 | n+1 => f n + 1"));
    assert_eq!(a["env"], 1, "{a}");
    let false_of = |c: &str, fact: &str| {
        format!(
            "open Lean Meta in\nrun_meta realizeConst ``{c} `{fact} do\n  addDecl <| .axiomDecl \
             {{ name := `{fact}, levelParams := [], type := mkConst ``False, isUnsafe := false }}"
        )
    };
    let wrong = [
        ("", "Lean.Name.isPrefixOf", "Lean.Name.isPrefixOf.eq_1"),
        ("", "f", "f.eq_1"),
        (
            READ_THE_TABLE,
            "Lean.Name.isPrefixOf",
            "Lean.Name.isPrefixOf.eq_1",
        ),
        (READ_THE_TABLE, "f", "f.eq_1"),
    ];
    for (first, c, fact) in wrong {
        let left = r.ask(cmd(1, &format!("{first}{}", false_of(c, fact))));
        assert_eq!(left["slean"]["axioms"], json!([fact]), "{left}");
        // a proof on the same environment that uses the fact by its name
        let a = r.ask(cmd(1, &format!("{first}theorem w : 1 = 2 := {fact}.elim")));
        assert!(a.to_string().contains("\"severity\":\"error\""), "{a}");
        // and one that is right
        let a = r.ask(cmd(
            1,
            "theorem ok (p : Lean.Name) : p.isPrefixOf p = true ∧ f 0 = 1 := \
             ⟨by cases p <;> simp [Lean.Name.isPrefixOf], by simp [f]⟩",
        ));
        assert!(a.get("messages").is_none(), "{a}");
        assert_eq!(a["slean"]["axioms"], json!([]), "{a}");
        // a command that goes on from the one that left it has it, as an axiom
        let on = left["env"].as_u64().unwrap();
        let a = r.ask(cmd(on, &format!("example : 1 = 2 := {fact}.elim")));
        assert_eq!(a["slean"]["axioms"], json!([fact]), "{a}");
    }
    assert_eq!(r.end().0, Some(0));
}

/// A module that registers extensions, one with a reference in its state.
const LATER: &str = r#"import Lean
open Lean
initialize laterExt : SimplePersistentEnvExtension Nat Nat ←
  registerSimplePersistentEnvExtension { name := `laterExt, addEntryFn := (· + ·), addImportedFn := fun es => 1000 + es.size }
initialize laterMap : MapDeclarationExtension Nat ← mkMapDeclarationExtension `laterMap
structure Cell where
  ref : Option (IO.Ref Nat) := none
  deriving Inhabited
def Cell.new : IO Cell := return { ref := some (← IO.mkRef 0) }
initialize laterRef : PersistentEnvExtension Nat Nat Cell ←
  registerPersistentEnvExtension { name := `laterRef, mkInitial := Cell.new, addImportedFn := fun _ => Cell.new
                                   addEntryFn := fun s _ => s, exportEntriesFn := fun _ => #[] }
"#;

/// What the extensions of [`LATER`] are in the environment of these commands: each one's entries, an entry that's added and
/// what the module's file has of it, and how often the reference was counted up.
const ASKS_LATER: &str = r#"open Lean Elab Command in
run_cmd
  let env ← getEnv
  for e in ← persistentEnvExtensionsRef.get do
    if e.name == `laterExt || e.name == `laterMap then
      let s := e.toEnvExtension.getState env
      let first := e.getModuleEntries env (show ModuleIdx from (0 : Nat))
      let all := e.getModuleEntries (level := .private) env (show ModuleIdx from (0 : Nat))
      let code := e.getModuleIREntries env (show ModuleIdx from (0 : Nat))
      logInfo m!"{e.name} {s.importedEntries.size == env.header.moduleNames.size} {[first.size, all.size, code.size]}"
open Lean Elab Command in
run_cmd
  let some e := (← persistentEnvExtensionsRef.get).find? (·.name == `laterExt) | throwError "none"
  let ext : SimplePersistentEnvExtension Nat Nat := unsafe unsafeCast e
  let before ← getEnv
  let after := ext.addEntry before 5
  let written := (← mkModuleData after).entries.find? (·.1 == `laterExt)
  logInfo m!"{ext.getState after - ext.getState before} {written.map (·.2.size)}"
open Lean Elab Command in
run_cmd
  let some e := (← persistentEnvExtensionsRef.get).find? (·.name == `laterRef) | throwError "none"
  let some r := (unsafe unsafeCast (e.getState (← getEnv)) : Option (IO.Ref Nat)) | throwError "no cell"
  r.modify (· + 1)
  logInfo m!"{← r.get}"
"#;

/// spec 034 FR17: after an import whose module registers extensions, an environment and a proof state from before it have
/// their initial states, an array of entries for each of their modules, and the same states in every command. (Lean's own
/// functions panic there. The answers are those of stock v4.36.0 in an import of `Lean` made after the module's.)
#[test]
fn an_earlier_environment_has_what_was_registered_since() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let dir = Dir::new("since");
    build_module(&toolchain, &dir.0, "Later", LATER);
    let mut r = Repl::on_path(&toolchain, &dir.0);
    let of = |env: u64, c: &str| json!({"env": env, "cmd": c});
    assert_eq!(r.ask(json!({"cmd": "import Lean"}))["env"], 0);
    let own = "def own : Nat → Nat | 0 => 1 | n+1 => own n + 1\n\
               theorem foo (a b : Nat) (h : a = b) : b = a := by\n  sorry";
    let a = r.ask(of(0, own));
    assert_eq!(a["env"], 1, "{a}");
    assert_eq!(a["sorries"][0]["proofState"], 0, "{a}");
    assert_eq!(r.ask(json!({"cmd": "import Later"}))["env"], 2);
    for (env, counted) in [(0, "1"), (1, "2"), (0, "3")] {
        let a = r.ask(of(env, ASKS_LATER));
        let entries = ["laterExt true [0, 0, 0]", "laterMap true [0, 0, 0]"];
        let expected = [entries[0], entries[1], "5 some (1)", counted];
        assert_eq!(said(&a), expected, "{a}");
    }
    // facts about an imported constant and about one that the environment declared before
    let facts = "example (p : Lean.Name) : p.isPrefixOf p = true ∧ own 0 = 1 := \
                 ⟨by cases p <;> simp [Lean.Name.isPrefixOf], by simp [own]⟩";
    let a = r.ask(of(1, facts));
    assert!(a.get("messages").is_none(), "{a}");
    let a = r.ask(json!({"proofState": 0, "tactic": "exact h.symm"}));
    assert_eq!(a["proofStatus"], "Completed", "{a}");
    assert_eq!(r.end(), (Some(0), String::new()));
}

/// An extension whose `mkInitial` throws the second time.
const THROWS: &str = r#"import Lean
open Lean
initialize times : IO.Ref Nat ← IO.mkRef 0
initialize throws : EnvExtension Nat ← registerEnvExtension do
  let n ← times.modifyGet fun n => (n, n + 1)
  if n > 0 then throw <| IO.userError s!"made {n} times" else pure 7
"#;

/// spec 034 FR17: where the state of an extension registered since can't be made, nothing runs on an earlier environment or
/// proof state: every request on one answers what `mkInitial` threw. (An import of `Lean` made after the module's fails with
/// these words in stock Lean.)
#[test]
fn an_earlier_environment_without_a_state_runs_nothing() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let dir = Dir::new("throws");
    build_module(&toolchain, &dir.0, "Throws", THROWS);
    let mut r = Repl::on_path(&toolchain, &dir.0);
    assert_eq!(r.ask(json!({"cmd": "import Lean"}))["env"], 0);
    let a = r.ask(json!({"cmd": "theorem foo : 1 = 1 := by\n  sorry", "env": 0}));
    assert_eq!(a["sorries"][0]["proofState"], 0, "{a}");
    assert_eq!(r.ask(json!({"cmd": "import Throws"}))["env"], 2);
    let on_it = json!({"cmd": "def a := 1", "env": 0});
    let tactic = json!({"proofState": 0, "tactic": "rfl"});
    let told = |a: &Value| {
        a["message"]
            .as_str()
            .unwrap_or_else(|| panic!("{a}"))
            .to_owned()
    };
    assert_eq!(told(&r.ask(on_it.clone())), "made 1 times");
    assert_eq!(told(&r.ask(tactic)), "Lean error:\nmade 2 times");
    let to = dir.0.join("pickled");
    assert_eq!(
        told(&r.ask(json!({"pickleTo": to, "env": 0}))),
        "made 3 times"
    );
    let a = r.ask(json!({"slean": {"commands": [on_it, {"cmd": "def b := 1", "env": 2}]}}));
    let results = a["slean"]["results"].as_array().unwrap();
    assert!(told(&results[0]).starts_with("made "), "{a}");
    assert_eq!(results[1]["env"], 3, "{a}");
    assert_eq!(r.end(), (Some(0), String::new()));
}

/// spec 034 FR8, FR17: the commands of a batch on earlier environments have the states of extensions that an import of the
/// same batch registers, too.
#[test]
fn a_batch_imports_before_its_commands_run() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let dir = Dir::new("batch-imports");
    build_module(&toolchain, &dir.0, "Later", LATER);
    let mut r = Repl::on_path(&toolchain, &dir.0);
    assert_eq!(r.ask(json!({"cmd": "import Lean"}))["env"], 0);
    let own = "def own : Nat → Nat | 0 => 1 | n+1 => own n + 1";
    assert_eq!(r.ask(json!({"cmd": own, "env": 0}))["env"], 1);
    // facts about constants from before the import, a command of each
    let fact = |i: usize| {
        let of = [
            "Lean.Name.isPrefixOf",
            "Lean.Name.replacePrefix",
            "Nat.gcd",
            "own",
        ][i % 4];
        format!(
            "run_meta discard <| Lean.Meta.getEqnsFor? ``{of}\nexample : own {i} = {i} + 1 := by simp [own]"
        )
    };
    let mut commands = vec![json!({"cmd": "import Later"})];
    commands.extend((0..24).map(|i| json!({"cmd": fact(i), "env": 1})));
    commands.push(json!({"cmd": ASKS_LATER, "env": 0}));
    commands.push(json!({"cmd": "import Lean\nexample := laterExt"}));
    let a = r.ask(json!({"slean": {"commands": commands}}));
    let results = a["slean"]["results"].as_array().unwrap();
    assert_eq!(results.len(), 27, "{a}");
    for (i, a) in results[1..25].iter().enumerate() {
        assert!(a.get("messages").is_none(), "{}: {a}", fact(i));
        assert_eq!(a["env"], 3 + i, "{a}");
    }
    let entries = ["laterExt true [0, 0, 0]", "laterMap true [0, 0, 0]"];
    assert_eq!(
        said(&results[25]),
        [entries[0], entries[1], "5 some (1)", "1"]
    );
    // (a session is one process, as the reference REPL's: but a module's own names are its importers')
    assert_eq!(said(&results[26]), ["Unknown identifier `laterExt`"]);
    assert_eq!(r.end(), (Some(0), String::new()));
}

/// A module that registers an attribute and an option some time after its first initializer began.
const REGISTERS_LATE: &str = r#"import Lean
open Lean
initialize IO.sleep 2000
initialize registerBuiltinAttribute { name := `late, descr := "", add := fun n _ _ => logInfo m!"late on {n}" }
initialize registerTraceClass `late
"#;

/// spec 034 FR9: a batch's import that runs past its limit is left alone and goes on. What comes next waits for it: a
/// pickle with the same module has its attribute or its option, and so has a later import. (Without the wait the pickle's
/// import took the module for initialized, and nobody in the session had them any more.)
#[test]
fn an_import_waits_for_one_that_was_left_alone() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let dir = Dir::new("left-alone");
    build_module(&toolchain, &dir.0, "Late", REGISTERS_LATE);
    let (env, proof) = (dir.0.join("env"), dir.0.join("proof"));
    let mut r = Repl::on_path(&toolchain, &dir.0);
    let a = r.ask(json!({"cmd": "import Late\ntheorem t : 1 = 1 := by\n  sorry"}));
    assert_eq!(a["sorries"][0]["proofState"], 0, "{a}");
    assert_eq!(r.ask(json!({"pickleTo": env, "env": 0}))["env"], 0);
    r.ask(json!({"pickleTo": proof, "proofState": 0}));
    assert_eq!(r.end(), (Some(0), String::new()));

    let left_alone = json!({"slean": {"timeoutMs": 200, "commands": [{"cmd": "import Late"}]}});
    let mut r = Repl::on_path(&toolchain, &dir.0);
    let a = r.ask(left_alone.clone());
    assert_eq!(a["slean"]["results"][0]["slean"]["timeout"], true, "{a}");
    assert_eq!(r.ask(json!({"unpickleEnvFrom": env}))["env"], 0);
    let uses = "@[late] def x := 1";
    let a = r.ask(json!({"cmd": uses, "env": 0}));
    assert_eq!(said(&a), ["late on x"], "{a}");
    let a = r.ask(json!({"cmd": format!("import Late\n{uses}")}));
    assert_eq!(said(&a), ["late on x"], "{a}");
    assert_eq!(r.end(), (Some(0), String::new()));

    let mut r = Repl::on_path(&toolchain, &dir.0);
    r.ask(left_alone);
    let a = r.ask(json!({"unpickleProofStateFrom": proof}));
    assert_eq!(a["proofState"], 0, "{a}");
    let a = r.ask(json!({"proofState": 0, "tactic": "set_option trace.late true in rfl"}));
    assert_eq!(a["proofStatus"], "Completed", "{a}");
    assert_eq!(r.end(), (Some(0), String::new()));
}

/// spec 034 FR9, spec 010 FR118: a tactic and a command that never end, in a batch and alone: each is answered with a timeout, and the session goes on after more of them than it has threads. (Each
/// held one of Lean's workers for good, in the released 1.26.0 and 1.27.0: after as many as there were the session never answered again.)
#[test]
fn a_session_outlives_what_never_ends() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let dir = Dir::new("never-ends");
    let tactic = "run_tac do repeat (pure () : Lean.Elab.Tactic.TacticM Unit)";
    let command = "run_cmd do repeat (pure () : Lean.Elab.Command.CommandElabM Unit)";
    for threads in [1, 2] {
        let mut c = slean_tool(&toolchain, "repl");
        c.current_dir(&dir.0)
            .env_remove("SLEAN_REPL_SERVER")
            .env("LEAN_NUM_THREADS", threads.to_string());
        let mut r = Repl::of(c);
        let stops = r.ends_after(Duration::from_secs(240));
        let start = "import Lean\ntheorem t : 1 + 1 = 2 := by\n  sorry";
        assert_eq!(r.ask(json!({"cmd": start}))["env"], 0);
        let is_late = |a: &Value| a["slean"]["timeout"] == true;
        let on = |cmd: &str| json!({"cmd": cmd, "env": 0});
        let ordinary = ["def a := 1", "theorem b : 2 + 2 = 4 := by decide"].map(on);
        // (a limit that what's ordinary keeps on this machine, which may be a slow one with little to spare)
        let begun = Instant::now();
        let a = r.ask(json!({"slean": {"commands": &ordinary}}));
        assert_eq!(a["slean"]["results"][1]["env"], 2, "{a}");
        let limit = (4 * begun.elapsed().as_millis() as u64).max(300);
        let mut env = 2;
        for round in 0..threads + 2 {
            let commands = [on(command), ordinary[0].clone(), ordinary[1].clone()];
            let a = r.ask(json!({"slean": {"timeoutMs": limit, "commands": commands}}));
            let results = a["slean"]["results"].as_array().unwrap();
            assert!(is_late(&results[0]), "{threads}, {round}: {a}");
            let envs = [&results[1]["env"], &results[2]["env"]];
            assert_eq!(envs, [env + 1, env + 2], "{threads}, {round}: {a}");
            let a = r.ask(json!({"proofState": 0, "slean": {"timeoutMs": limit, "tactics": ["rfl", tactic, "decide"]}}));
            let results = a["slean"]["results"].as_array().unwrap();
            assert!(is_late(&results[1]), "{threads}, {round}: {a}");
            for k in [0, 2] {
                assert_eq!(
                    results[k]["proofStatus"], "Completed",
                    "{threads}, {round}: {a}"
                );
            }
            // each by itself, too
            let a = r.ask(json!({"cmd": command, "env": 0, "slean": {"timeoutMs": limit}}));
            assert!(is_late(&a), "{threads}, {round}: {a}");
            let a =
                r.ask(json!({"proofState": 0, "tactic": tactic, "slean": {"timeoutMs": limit}}));
            assert!(is_late(&a), "{threads}, {round}: {a}");
            // one that names an environment of its own batch is checked in its turn, with the same limit
            let on = |env: u64, cmd: &str| json!({"cmd": cmd, "env": env});
            let commands = [
                on(0, "def d := 1"),
                on(env + 3, command),
                on(env + 3, "def e := d"),
            ];
            let a = r.ask(json!({"slean": {"timeoutMs": limit, "commands": commands}}));
            let results = a["slean"]["results"].as_array().unwrap();
            assert!(is_late(&results[1]), "{threads}, {round}: {a}");
            assert_eq!([&results[0]["env"], &results[2]["env"]], [env + 3, env + 4]);
            // and what the reference REPL has: a command after all these, whose proof is a task of Lean's
            env += 5;
            let a = r.ask(
                json!({"cmd": "theorem c : ∀ n : Nat, n + 0 = n := by intro n; rfl", "env": 0}),
            );
            assert_eq!(a["env"], env, "{threads}, {round}: {a}");
        }
        assert_eq!(r.end(), (Some(0), String::new()));
        drop(stops);
    }
}

/// spec 034 FR9, spec 010 FR118: what a program has registered with a cancel token runs as that is set or goes, and may never end: for a tactic and a command that run past their limit, for a tactic
/// that ends in time, and for what a tactic gives that came too late. The session goes on after more of each than it has threads. (It ran on the thread that waits for all of them. By alloc-proof.)
#[test]
fn a_session_outlives_what_a_cancel_token_calls() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let dir = Dir::new("tokens");
    let spins = "(do repeat (IO.sleep 100))";
    let with = |token: &str, then: &str| {
        format!("(do\n  if let some tk := {token}.cancelTk? then\n    tk.onSet {spins}\n  {then})")
    };
    let of_tactic = "(← readThe Lean.Core.Context)";
    let asks = "repeat (Lean.Core.checkInterrupted : Lean.CoreM Unit)";
    let late = format!("run_tac {}", with(of_tactic, asks));
    let in_time = format!("((run_tac {}); rfl)", with(of_tactic, "pure ()"));
    let of_its_own = format!(
        "run_tac (do\n  let tk ← IO.CancelToken.new\n  tk.onSet {spins}\n  \
         Lean.logInfo (.lazy fun _ => do let _ ← tk.isSet; return m!\"x\")\n  IO.sleep 600)"
    );
    let asks = "repeat (Lean.Elab.Command.liftCoreM Lean.Core.checkInterrupted : \
                Lean.Elab.Command.CommandElabM Unit)";
    let command = format!("run_cmd {}", with("(← read)", asks));
    let tactic =
        |t: &str, ms: u32| json!({"proofState": 0, "tactic": t, "slean": {"timeoutMs": ms}});
    let limited = json!({"cmd": command, "env": 0, "slean": {"timeoutMs": 300}});
    let requests = [
        (tactic(&late, 300), true),
        (tactic(&in_time, 20_000), false),
        (tactic(&of_its_own, 300), true),
        (limited, true),
    ];
    for threads in [1, 2] {
        for (request, is_late) in &requests {
            let mut c = slean_tool(&toolchain, "repl");
            c.current_dir(&dir.0)
                .env_remove("SLEAN_REPL_SERVER")
                .env("LEAN_NUM_THREADS", threads.to_string());
            let mut r = Repl::of(c);
            let stops = r.ends_after(Duration::from_secs(120));
            let start = "import Lean\ntheorem t : 1 + 1 = 2 := by\n  sorry";
            assert_eq!(r.ask(json!({"cmd": start}))["env"], 0);
            for round in 0..threads + 2 {
                let a = r.ask(request.clone());
                let how = format!("{threads} threads, round {round}, {request}: {a}");
                match is_late {
                    true => assert_eq!(a["slean"]["timeout"], true, "{how}"),
                    false => assert_eq!(a["proofStatus"], "Completed", "{how}"),
                }
                let a = r.ask(tactic("rfl", 20_000));
                assert_eq!(a["proofStatus"], "Completed", "{how}, then {a}");
            }
            // (its end waits for what goes with its last environment, as the reference's does)
            r.child.kill().unwrap();
            r.child.wait().unwrap();
            drop(stops);
        }
    }
}

/// spec 034 FR9: a command on an earlier environment imports nothing, and waits for no import: neither where one that never ends was left alone, with a limit of its own or without one.
#[test]
fn an_import_that_never_ends_holds_up_no_command() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let dir = Dir::new("endless-import");
    let endless = "import Lean\ninitialize do\n  repeat (IO.sleep 100)\n";
    build_module(&toolchain, &dir.0, "Endless", endless);
    let mut r = Repl::on_path(&toolchain, &dir.0);
    let stops = r.ends_after(Duration::from_secs(120));
    assert_eq!(r.ask(json!({"cmd": "def a := 1"}))["env"], 0);
    let left_alone = json!({"slean": {"timeoutMs": 300, "commands": [{"cmd": "import Endless"}]}});
    for n in 0..2 {
        let a = r.ask(left_alone.clone());
        assert_eq!(a["slean"]["results"][0]["slean"]["timeout"], true, "{a}");
        let a = r.ask(json!({"cmd": "def b := a", "env": 0}));
        assert_eq!(a, json!({"env": 2 * n + 1}));
        let a = r.ask(json!({"cmd": "def c := a", "env": 0, "slean": {"timeoutMs": 20_000}}));
        assert_eq!(a, json!({"env": 2 * n + 2}));
    }
    assert_eq!(r.end(), (Some(0), String::new()));
    drop(stops);
}

/// spec 011 FR30: two packages whose configurations are Lean files, the first of which imports a module that registers
/// extensions: the second one's environment, which Lake keeps for all with the same imports, has their states. (Stock Lake
/// panics there, and ends.)
#[test]
fn a_configuration_has_what_an_earlier_one_registered() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let dir = Dir::new("configurations");
    let root = dir.0.join("a");
    let package = |at: &Path, name: &str, imports: &str, more: &str| {
        std::fs::create_dir_all(at).unwrap();
        let text = format!(
            "import Lake\n{imports}open Lake DSL Lean Elab Command\npackage {name}\nlean_lib M{name}\n{more}"
        );
        std::fs::write(at.join("lakefile.lean"), text).unwrap();
        std::fs::write(at.join(format!("M{name}.lean")), "def x := 1\n").unwrap();
    };
    // (Lake takes the last one first)
    package(
        &root,
        "a",
        "",
        "require c from \"c\"\nrequire b from \"b\"\n",
    );
    package(&root.join("b"), "b", "import Later\n", "");
    package(&root.join("c"), "c", "", ASKS_LATER);
    let modules = dir.0.join("modules");
    std::fs::create_dir_all(&modules).unwrap();
    build_module(&toolchain, &modules, "Later", LATER);
    let out = slean_tool(&toolchain, "lake")
        .arg("build")
        .current_dir(&root)
        .env("LEAN_PATH", &modules)
        .output()
        .unwrap();
    let text = String::from_utf8_lossy(&[out.stdout, out.stderr].concat()).into_owned();
    assert!(out.status.success(), "{text}");
    let entries = ["laterExt true [0, 0, 0]", "laterMap true [0, 0, 0]"];
    for said in [entries[0], entries[1], ": 5 some (1)", ": 1"] {
        let is = |l: &str| l.replace('\\', "/").contains("c/lakefile.lean:") && l.ends_with(said);
        assert!(text.lines().any(is), "{said}: {text}");
    }
}

/// spec 034 FR10 (spec 033 FR12): the cheat check covers an `example` and a theorem undone, also among
/// commands checked side by side, each answer naming its own command's only.
#[test]
fn the_cheat_check_covers_what_the_environment_lacks() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let dir = Dir::new("cheat");
    let mut r = Repl::start(&toolchain, None, &dir.0);
    let a = r.ask(json!({"cmd": UNCHECKED.replace("set_option debug.skipKernelTC true\n", "")}));
    assert_eq!(a["env"], 0, "{a}");
    let right = "example : 1 = 1 := rfl";
    let wrong = "set_option debug.skipKernelTC true in\nexample : 1 = 2 := by unchecked";
    let undone = "set_option debug.skipKernelTC true in\nundone theorem t : 1 = 2 := by unchecked";
    let native = "example : 2 + 2 = 4 := by native_decide";
    let commands: Vec<&str> = [right, wrong, right, undone, right, native].repeat(5);
    let check = |c: &str, a: &Value| {
        let s = &a["slean"];
        assert_eq!(
            s["kernel"].is_string(),
            c == wrong || c == undone,
            "{c}: {a}"
        );
        // (what the kernel refuses is an axiom of its own: spec 014 FR103)
        let axioms = s["axioms"].as_array().unwrap();
        assert_eq!(axioms.len(), usize::from(c != right), "{c}: {a}");
        assert_eq!(
            s["declarations"],
            json!([if c == undone { "t" } else { "_example" }]),
            "{c}: {a}"
        );
    };
    for c in &commands[..6] {
        check(
            c,
            &r.ask(json!({"env": 0, "cmd": c, "slean": {"cheatCheck": true}})),
        );
    }
    let batch: Vec<Value> = commands
        .iter()
        .map(|c| json!({"env": 0, "cmd": c}))
        .collect();
    let a = r.ask(json!({"slean": {"commands": batch, "cheatCheck": true}}));
    let results = a["slean"]["results"].as_array().unwrap();
    assert_eq!(results.len(), commands.len(), "{a}");
    for (c, a) in commands.iter().zip(results) {
        check(c, a);
    }
    // and names nothing of a command beside it that nobody asked about
    let beside: Vec<Value> = commands
        .iter()
        .flat_map(|c| {
            [
                json!({"env": 0, "cmd": format!("def beside := 1\n{c}")}),
                json!({"env": 0, "cmd": c, "slean": {"cheatCheck": true}}),
            ]
        })
        .collect();
    r.send(&beside);
    for c in &commands {
        r.answer();
        check(c, &r.answer());
    }
    assert_eq!(r.end().0, Some(0));
}

/// spec 034 FR13: a client of `slean repl --serve` changes nothing another client sees, finds its files
/// in its own directory, and ends as a session of a process of its own ends.
#[test]
fn a_client_changes_nothing_another_sees() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let dir = Dir::new("clients");
    let sock = dir.0.join("server.sock");
    let server = slean_tool(&toolchain, "repl")
        .args(["--serve", sock.to_str().unwrap()])
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn()
        .unwrap();
    let _server = Server(server);
    let warned = json!({"cmd": "import Lean\ntheorem t (n : Nat) : True := trivial"});
    let mut own = Repl::start(&toolchain, None, &dir.0);
    let want = own.ask(warned.clone());
    assert!(
        want.to_string().contains("linter.unusedVariables"),
        "{want}"
    );
    drop(own.end());

    let mut one = Repl::start(&toolchain, Some(&sock), &dir.0);
    let a =
        one.ask(json!({"cmd": "import Lean\nopen Lean Elab Command\nrun_cmd lintersRef.set #[]"}));
    assert_eq!(a, json!({"env": 0}), "{a}");
    let there = dir.0.join("there");
    std::fs::create_dir_all(&there).unwrap();
    std::fs::write(there.join("x.lean"), "#eval 40 + 2").unwrap();
    let mut two = Repl::start(&toolchain, Some(&sock), &there);
    assert_eq!(two.ask(warned), want);
    let a = two.ask(json!({"path": "x.lean"}));
    assert_eq!(a["messages"][0]["data"], "42", "{a}");
    assert_eq!(two.end(), (Some(0), String::new()));

    // the first one ends its own process; the server and a third client go on
    writeln!(
        one.stdin,
        "{}\n",
        json!({"env": 0, "cmd": "#eval (IO.Process.exit 7 : IO Unit)"})
    )
    .unwrap();
    assert_eq!(one.end().0, Some(7));
    let mut three = Repl::start(&toolchain, Some(&sock), &dir.0);
    assert_eq!(
        three.ask(json!({"cmd": "#eval 1 + 1"}))["messages"][0]["data"],
        "2"
    );
    drop(three.end());
}

/// spec 034 FR10: a command that runs its own code can change Lean's tables, and with them what the
/// same client's later commands print, as in one `lean` process, but not what the cheat check
/// accepts: a wrong proof is refused after the linters, an attribute, the builtin elaborators and the
/// options it goes by were taken away or replaced, on the environment it had and on a new import.
#[test]
fn no_table_a_command_changes_makes_a_wrong_proof_pass() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let dir = Dir::new("tables");
    let mut r = Repl::start(&toolchain, None, &dir.0);
    let header = UNCHECKED.replace("set_option debug.skipKernelTC true\n", "");
    assert_eq!(r.ask(json!({"cmd": header}))["env"], 0);
    let wrong =
        "set_option debug.skipKernelTC true in\ntheorem t (n : Nat) : 1 = 2 := by unchecked";
    let refused = |a: &Value| {
        assert!(a["slean"]["kernel"].is_string(), "{a}");
        assert_eq!(a["slean"]["declarations"], json!(["t"]), "{a}");
    };
    let ask = |r: &mut Repl, c: &str, env: Option<u64>| {
        r.ask(json!({"cmd": c, "env": env, "slean": {"cheatCheck": true}}))
    };
    let before = ask(&mut r, wrong, Some(0));
    refused(&before);
    assert!(
        before.to_string().contains("linter.unusedVariables"),
        "{before}"
    );
    let changes = [
        "run_cmd lintersRef.set #[]",
        "run_cmd attributeMapRef.modify fun m => m.erase `simp",
        "run_cmd attributeMapRef.modify fun m => m.insert `command_elab (m.get! `simp)",
        "run_cmd Elab.Tactic.tacticElabAttribute.tableRef.set {}",
        "run_cmd Elab.Term.termElabAttribute.tableRef.modify fun t => t.insert `Lean.Parser.Term.app []",
        "run_cmd inheritedTraceOptions.set {}",
    ];
    for c in changes {
        let a = r.ask(json!({"cmd": c, "env": 0}));
        assert!(!a.to_string().contains("\"error\""), "{c}: {a}");
        let after = ask(&mut r, wrong, Some(0));
        refused(&after);
        assert!(
            !after.to_string().contains("linter.unusedVariables"),
            "the linters are gone: {after}"
        );
    }
    let a = ask(&mut r, &format!("{header}{wrong}"), None);
    assert!(
        a["slean"]["kernel"].is_string() || a.to_string().contains("\"severity\":\"error\""),
        "{a}"
    );
    drop(r.end());
}

/// spec 034 FR16: requests sent together run one after another, in the order they were sent, whatever
/// their text says about what they do: here each is a command its user defined, which appends a line
/// to a file. (Until Dec 22, 2026 a request whose text held none of a list of words ran beside the
/// ones before it.)
#[test]
fn requests_run_in_the_order_they_were_sent() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let dir = Dir::new("order");
    let mut r = Repl::start(&toolchain, None, &dir.0);
    r.ask(json!({"cmd": "import Lean\nopen Lean Elab Command in\nelab \"mark \" s:str : command => do\n  \
        let h ← IO.FS.Handle.mk \"order.txt\" .append\n  h.putStrLn s.getString\n\
        def slow : Nat → Nat | 0 => 1 | n+1 => slow n + slow n"}));
    let lines: Vec<String> = (0..24).map(|i| i.to_string()).collect();
    let requests: Vec<Value> = lines
        .iter()
        .enumerate()
        .map(|(i, l)| {
            // some take longer than the ones after them
            let n = if i % 3 == 1 { 14 - i / 6 } else { 1 };
            let first = format!("example : slow {n} = 2 ^ {n} := by decide");
            json!({"env": 0, "cmd": format!("{first}\nmark \"{l}\"")})
        })
        .collect();
    r.send(&requests);
    for i in 0..lines.len() {
        assert_eq!(r.answer()["env"], i + 1);
    }
    let marked = std::fs::read_to_string(dir.0.join("order.txt")).unwrap();
    assert_eq!(marked.lines().collect::<Vec<_>>(), lines);
    assert_eq!(r.end().0, Some(0));
}

/// spec 034 FR1: a tactic's constants are told however often its term has them: 40 sums, each of the one before and itself, are 40
/// objects, and 2^40 numbers where they are written out.
#[test]
fn a_tactic_s_constants_are_looked_for_in_each_part_once() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let dir = Dir::new("parts");
    let mut r = Repl::start(&toolchain, None, &dir.0);
    let tactic = "import Lean\nopen Lean Elab Tactic\nelab \"sums\" : tactic => do\n  \
                  let sum := (List.range 40).foldl (fun e _ => mkApp2 (mkConst ``Nat.add) e e) (mkConst ``Nat.zero)\n  \
                  (← getMainGoal).assign (mkApp (.lam `x (mkConst ``Nat) (mkConst ``True.intro) .default) sum)";
    assert_eq!(r.ask(json!({"cmd": tactic}))["env"], 0);
    let a = r.ask(json!({"env": 0, "cmd": "theorem t : True := by sums", "allTactics": true}));
    let used = a["tactics"][0]["usedConstants"].as_array();
    let mut used: Vec<&str> = (used.expect("a tactic").iter())
        .filter_map(Value::as_str)
        .collect();
    used.sort_unstable();
    assert_eq!(used, ["Nat", "Nat.add", "Nat.zero", "True.intro"], "{a}");
    assert_eq!(r.end().0, Some(0));
}

/// spec 004 FR26: what's no command of slean's is a file's name to `lean`, and to `slean`, as it is to official Lean: with no such file each says that there's none, and one with more words
/// behind it asks for one file name.
#[test]
fn what_is_no_command_is_a_file_s_name() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let stock = slean_test_env::stock_toolchain().unwrap();
    let dir = Dir::new("no-commands");
    let said = |program: &Path, called: &str, args: &[&str]| {
        let mut lean = Command::new(program);
        #[cfg(unix)]
        std::os::unix::process::CommandExt::arg0(&mut lean, called);
        let _ = called;
        lean.env_remove("LEAN_SYSROOT");
        let out = lean.args(args).current_dir(&dir.0).output().unwrap();
        let text = String::from_utf8_lossy(&[out.stdout, out.stderr].concat()).into_owned();
        // (where the system has no such way, each says its own path)
        let text = text.replace(&*program.to_string_lossy(), called);
        // (behind the first line, how `lean` is called: its version is the toolchain's)
        let first = text.lines().take(2).map(str::to_string).collect::<Vec<_>>();
        (out.status.code(), first)
    };
    let lean = |of: &Path| {
        of.join("bin/lean")
            .with_extension(std::env::consts::EXE_EXTENSION)
    };
    // (each says of an option that it doesn't know by which name it was started)
    for called in ["lean", "slean"] {
        for word in ["build", "setup-file", "serve", "snapshot", "export"] {
            for args in [
                &[word][..],
                &[word, "Lib", "--no-build"],
                &[word, "--", "x"],
            ] {
                let is = said(&lean(&stock), called, args);
                assert_ne!(is.0, Some(0), "{args:?}");
                assert_eq!(
                    said(&lean(&toolchain), called, args),
                    is,
                    "{called} {args:?}"
                );
            }
        }
    }
}

/// spec 004 FR26: with files called `repl` and `check` in the directory, which `lean repl` and `lean check` compile, the processes that slean
/// starts for these commands are still theirs: the REPL answers, by itself and through a server, and so does a batch.
#[cfg(unix)]
#[test]
fn files_called_as_commands_are_in_no_workers_way() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let dir = Dir::new("called-as-commands");
    for name in ["repl", "check"] {
        let text = format!("#eval \"the file {name}\"\n");
        std::fs::write(dir.0.join(name), text).unwrap();
        let mut lean = slean_tool(&toolchain, "lean");
        let out = lean.arg(name).current_dir(&dir.0).output().unwrap();
        // (as official Lean prints it: files_called_as_commands.scenario)
        let said = String::from_utf8_lossy(&out.stdout).into_owned();
        assert_eq!(said, format!("\"the file {name}\"\n"));
    }
    let define = json!({"cmd": "def x := 1"});
    let mut own = Repl::start(&toolchain, None, &dir.0);
    assert_eq!(own.ask(define.clone()), json!({"env": 0}));
    assert_eq!(own.end(), (Some(0), String::new()));

    let sock = dir.0.join("server.sock");
    let server = slean_tool(&toolchain, "repl")
        .args(["--serve", sock.to_str().unwrap()])
        .current_dir(&dir.0)
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn()
        .unwrap();
    let _server = Server(server);
    let started = std::time::Instant::now();
    while !sock.exists() {
        assert!(started.elapsed().as_secs() < 60, "no server after a minute");
        std::thread::sleep(std::time::Duration::from_millis(20));
    }
    let mut served = Repl::start(&toolchain, Some(&sock), &dir.0);
    assert_eq!(served.ask(define), json!({"env": 0}));
    assert_eq!(served.end().0, Some(0));

    // (`slean check`: `lean`'s would be the file)
    let batch = dir.0.join("batch.jsonl");
    let file = json!({"id": "a", "code": "theorem t : 1 + 1 = 2 := rfl"});
    std::fs::write(&batch, format!("{file}\n")).unwrap();
    let mut slean = slean_tool(&toolchain, "lean");
    std::os::unix::process::CommandExt::arg0(&mut slean, "slean");
    let out = slean
        .args(["check", batch.to_str().unwrap()])
        .current_dir(&dir.0)
        .output()
        .unwrap();
    let answer: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert!(ok(&answer), "{answer}");
}
