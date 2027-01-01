//! spec 004 FR86, FR88: a process of slean's that crashes, or runs on another toolchain's library, leaves a line in the file that
//! `SLEAN_INTERNAL_CRASHES` names; and one that writes into what an import built crashes (spec 003 FR33). And what an import leaves to be made
//! isn't made for a file that doesn't read it (spec 017 FR59, FR72). On slean's toolchain.

use std::path::{Path, PathBuf};

/// A directory of the test's own, gone when it drops.
struct Dir(PathBuf);

impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// How `lean` on a file of `text` ends, and the lines that it leaves.
fn lean(toolchain: &Path, dir: &Path, text: &str) -> (Option<i32>, Vec<String>) {
    let (file, crashes) = (dir.join("A.lean"), dir.join("crashes.txt"));
    let _ = std::fs::remove_file(&crashes);
    std::fs::write(&file, text).unwrap();
    let out = slean_test_env::slean_tool(toolchain, "lean")
        .arg(&file)
        .env("SLEAN_INTERNAL_CRASHES", &crashes)
        .output()
        .unwrap();
    let left = std::fs::read_to_string(&crashes).unwrap_or_default();
    (
        out.status.code(),
        left.lines().map(str::to_string).collect(),
    )
}

/// An internal panic ends `lean` with the exit code of an error, and a stack that is overflown aborts it: both leave a line
/// that names the file. An error in the file, and a panic of Lean's, after which it goes on, leave none.
#[test]
fn a_process_that_crashes_leaves_a_line() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let dir = std::env::temp_dir().join(format!("slean-crashes-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let dir = Dir(dir);
    let run = |text: &str| lean(&toolchain, &dir.0, text);

    let (code, left) = run("#eval (1 <<< 1000000000000 : Nat)\n");
    assert_eq!(code, Some(1));
    let [line] = &left[..] else {
        panic!("{left:?}")
    };
    assert!(
        line.contains("A.lean: INTERNAL PANIC: Nat.shiftl exponent is too big"),
        "{line}"
    );
    let deep = "partial def f (n : Nat) : Nat := f (n + 1) + 1\n#eval f 0\n";
    let (code, left) = run(deep);
    assert_eq!(code, slean_test_env::ABORTED);
    assert!(left[0].contains("A.lean: stack overflow"), "{left:?}");

    assert_eq!(run("example : False := trivial\n"), (Some(1), vec![]));
    assert_eq!(run("#eval (#[] : Array Nat)[1]!\n"), (Some(0), vec![]));
}

/// spec 010 FR101: a command that ends the process does so once what those above it say is printed, however busy the machine is:
/// by an exit, and by a number that no machine holds; also where a linter still works on a command further up, whose word comes first.
/// It waits for nothing that stands behind itself, nor for what never comes: two tasks that end the process at once don't wait for each
/// other, and of what stands behind a proof that ends it nothing is said.
#[test]
fn what_a_command_says_comes_before_the_end_of_the_process() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let dir = std::env::temp_dir().join(format!("slean-last-lines-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let dir = Dir(dir);
    let run = |name: &str| {
        let mut lean = slean_test_env::slean_tool(&toolchain, "lean");
        // (a crash that is meant: the line that says so goes into a file of this test's, and not into the full check's)
        lean.env("SLEAN_INTERNAL_CRASHES", dir.0.join("crashes"));
        let ran = lean.arg(name).current_dir(&dir.0).output();
        let ran = ran.unwrap();
        (ran.status.code(), String::from_utf8(ran.stdout).unwrap())
    };
    let above = "#eval (1, 2)\ndef f := bad\n#check Nat\n";
    let said =
        "(1, 2)\nA.lean:2:9: error(lean.unknownIdentifier): Unknown identifier `bad`\nNat : Type\n";
    for (end, code) in [
        ("IO.Process.exit 3 : IO Unit", 3),
        ("1 <<< 1000000000000 : Nat", 1),
    ] {
        std::fs::write(dir.0.join("A.lean"), format!("{above}#eval ({end})\n")).unwrap();
        // more processes than processors, so that a thread waits for one when it wakes up
        let at_once = 2 * std::thread::available_parallelism()
            .map_or(8, |n| n.get())
            .min(100);
        std::thread::scope(|s| {
            for _ in 0..at_once {
                s.spawn(|| assert_eq!(run("A.lean"), (Some(code), said.to_string())));
            }
        });
    }

    let linter = "import Lean\nopen Lean Elab Command\n\
         #eval show IO Unit from lintersRef.modify (·.push { run := fun _ => do IO.sleep 100; logInfo \"linted\" })\n\
         #eval 1\n#eval 2\n#eval (IO.Process.exit 3 : IO Unit)\n#eval 4\n";
    let two = "#eval 1\n#eval show IO Unit from do\n  for _ in [0, 1] do\n    let _ ← IO.asTask (IO.Process.exit 3 : IO Unit)\n  \
         IO.sleep 60000\n#eval 4\n";
    let proof =
        "#eval 1\ntheorem t : 1 <<< 1000000000000 = 0 := by decide\n#check Nat\n#check Int\n";
    for (name, text, code, said) in [
        ("L.lean", linter, 3, "linted\n1\nlinted\n2\nlinted\n"),
        ("T.lean", two, 3, "1\n"),
        ("P.lean", proof, 1, "1\n"),
    ] {
        std::fs::write(dir.0.join(name), text).unwrap();
        for _ in 0..10 {
            let begun = std::time::Instant::now();
            assert_eq!(run(name), (Some(code), said.to_string()), "{name}");
            let took = begun.elapsed();
            assert!(took.as_secs() < 30, "{name}: {took:?}");
        }
    }
}

/// spec 003 FR33: what an import built of Lean's library can't be written, a constant as little as the map that has its
/// name, or its module's array that has it, whichever way the file comes to it first, and before that one is filled as little as after:
/// a file that writes there ends its process, though it writes only what was there, and on Linux it says why. One that
/// writes so into a constant of its own goes on. (Each step is noted in a file: what `#eval` prints is held until it's over.)
#[test]
fn a_write_into_an_imported_constant_ends_the_process() {
    const FILE: &str = r#"
import Lean
open Lean Meta

/-- Reads the 8 bytes at the address `p` and writes them there again. (By an array that's made when this runs: one that
the compiler knows is made once, and `uset` copies it first.) -/
@[noinline] unsafe def rewrite (p : USize) : IO Unit := do
  let a := (FloatArray.emptyWithCapacity 1).push (Float.ofNat (← IO.monoNanosNow))
  let start := ptrAddrUnsafe a
  let i := (p - (start + 24)) >>> 3
  let a := a.uset i (a.uget i lcProof) lcProof
  if ptrAddrUnsafe a != start then throw <| IO.userError "another array"

theorem own : 1 + 1 = 2 := rfl

/-- The constants of `Nat.add_comm`'s module as its data has them, and that one among them. -/
unsafe def inArray (env : Environment) : Array ConstantInfo × ConstantVal := Id.run do
  let some i := env.getModuleIdxFor? ``Nat.add_comm | return (#[], default)
  let all := env.header.moduleData[i.toNat]!.constants
  return (all, (all.find? (·.name == ``Nat.add_comm)).get!.toConstantVal)

/-- The first entries of a module. -/
def entriesOf (env : Environment) : Array EnvExtensionEntry :=
  (env.header.moduleData[0]!.entries.find? (!·.2.isEmpty)).get!.2

def note (what : String) : IO Unit := IO.FS.withFile "steps.txt" .append (·.putStrLn what)

#eval! show MetaM Unit from do
  let env ← getEnv
  let constant := fun n => do return (← getConstInfo n).toConstantVal
  let imported ← constant ``Nat.add_comm
  rewrite (ptrAddrUnsafe (← constant ``own))
  note "its own"
  rewrite (WHERE)
  note "an import's"
"#;
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let dir = std::env::temp_dir().join(format!("slean-closed-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let dir = Dir(dir);
    let (file, steps) = (dir.0.join("W.lean"), dir.0.join("steps.txt"));
    // (each run's crash is its own: the full check, which counts those of a test as its failures, doesn't hear of it)
    let crashes = dir.0.join("crashes.txt");
    for at in [
        "ptrAddrUnsafe imported",
        "ptrAddrUnsafe imported.name + 24",
        "ptrAddrUnsafe imported.type",
        "ptrAddrUnsafe env.constants.map₁.inner.1.buckets + 24",
        "ptrAddrUnsafe env.constants.map₁.inner.1 + 8",
        "ptrAddrUnsafe (inArray env).2",
        "ptrAddrUnsafe (inArray env).1 + 24",
        "ptrAddrUnsafe env.header.moduleData[0]!.constNames + 24",
        "ptrAddrUnsafe (entriesOf env) + 24",
    ] {
        std::fs::write(&file, FILE.replace("WHERE", at)).unwrap();
        let _ = std::fs::remove_file(&steps);
        let mut lean = slean_test_env::slean_tool(&toolchain, "lean");
        lean.env("SLEAN_INTERNAL_CRASHES", &crashes);
        let run = lean.arg(&file).current_dir(&dir.0).output().unwrap();
        let said = String::from_utf8_lossy(&run.stderr);
        assert!(!run.status.success(), "{at}: {said}");
        let done = std::fs::read_to_string(&steps).unwrap_or_default();
        assert_eq!(done, "its own\n", "{at}: {said}");
        let why = "(What is read of a module's file is read-only: ";
        let says_why = run.status.code().is_none() && said.contains(why);
        assert!(says_why || cfg!(not(target_os = "linux")), "{at}: {said}");
    }
}

/// spec 003 FR33: a constant that a file asks for by its name while another thread has the maps of all constants made, or imports the same modules, can't be written either: that thread has made it, or
/// a part of it, and may be in the middle of its work. (md-block's file; with the gap of Dec 29, 2026, 48 of 300 writes went through.)
#[test]
fn a_write_into_a_constant_that_another_thread_made_ends_the_process() {
    const FILE: &str = r#"
import Lean
open Lean Meta

/-- Reads the 8 bytes at the address `p` and writes them there again, as above. -/
@[noinline] unsafe def rewrite (p : USize) : IO Unit := do
  let a := (FloatArray.emptyWithCapacity 1).push (Float.ofNat (← IO.monoNanosNow))
  let start := ptrAddrUnsafe a
  let i := (p - (start + 24)) >>> 3
  let a := a.uset i (a.uget i lcProof) lcProof
  if ptrAddrUnsafe a != start then throw <| IO.userError "another array"

def namesOf (env : Environment) (m : Name) : Array Name := Id.run do
  for d in env.header.moduleData, n in env.header.moduleNames do
    if n == m then return d.constNames
  return #[]

def note (what : String) : IO Unit := IO.FS.withFile "steps.txt" .append (·.putStrLn what)

#eval! show MetaM Unit from do
  let env ← getEnv
  let names := namesOf env `Init.Data.List.Lemmas
  let name := names[NTH % names.size]!
  let other ← IO.asTask (prio := .dedicated) do
    if (← IO.monoNanosNow) == 0 then return 0
    return env.constants.map₁.fold (fun n _ _ => n + 1) 0
  let start ← IO.monoNanosNow
  while (← IO.monoNanosNow) - start < AFTER * 1000 do pure ()
  let c ← getConstInfo name
  note (if (← IO.getTaskState other) == .finished then "done" else "at work")
  rewrite (ptrAddrUnsafe c.toConstantVal)
  note "wrote"
"#;
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let dir = std::env::temp_dir().join(format!("slean-closed-by-two-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let dir = Dir(dir);
    let one = |i: usize| {
        let own = dir.0.join(i.to_string());
        std::fs::create_dir_all(&own).unwrap();
        // (from 8 to 20 ms the other one was at it where this was found)
        let file = FILE
            .replace("NTH", &(997 * i + 13).to_string())
            .replace("AFTER", &(500 * i).to_string());
        std::fs::write(own.join("W.lean"), file).unwrap();
        let mut lean = slean_test_env::slean_tool(&toolchain, "lean");
        lean.env("SLEAN_INTERNAL_CRASHES", own.join("crashes.txt"));
        let run = lean.arg("W.lean").current_dir(&own).output().unwrap();
        let said = String::from_utf8_lossy(&run.stderr).into_owned();
        let steps = std::fs::read_to_string(own.join("steps.txt")).unwrap_or_default();
        assert!(
            !run.status.success() && ["done\n", "at work\n"].contains(&&*steps),
            "run {i}: {steps}{said}"
        );
        steps
    };
    let how: Vec<String> = std::thread::scope(|s| {
        let all: Vec<_> = (0..6)
            .map(|t| s.spawn(move || (0..8).map(|k| one(8 * t + k)).collect::<Vec<_>>()))
            .collect();
        all.into_iter().flat_map(|t| t.join().unwrap()).collect()
    });
    assert!(
        how.iter().any(|steps| steps == "at work\n"),
        "no file came while the other thread was at work"
    );
}

/// spec 014 FR99: a file that writes over what the library says of an imported theorem's axioms isn't told that by any report: it has ended its process there (spec 003 FR33), or `#print axioms` and
/// `collectAxioms` go by the library's file. (Stock Lean says then that the theorem depends on none.) It writes into the entry in the table that a program gets, as the first one who asks for it, and
/// into what `collectAxioms` has given it.
#[test]
fn a_write_into_what_a_module_says_of_axioms_changes_no_report() {
    const FILE: &str = r#"
import Lean
open Lean Meta

/-- Writes 0 into the 8 bytes at the address `p`. (By an array that's made when this runs, as above.) -/
@[noinline] unsafe def zero (p : USize) : IO Unit := do
  let a := (FloatArray.emptyWithCapacity 1).push (Float.ofNat (← IO.monoNanosNow))
  let start := ptrAddrUnsafe a
  let i := (p - (start + 24)) >>> 3
  let a := a.uset i 0.0 lcProof
  if ptrAddrUnsafe a != start then throw <| IO.userError "another array"

/-- What the table has for `Classical.em`. -/
def inTheTable : MetaM (Array Name) := do
  let env ← getEnv
  let some ext := (← persistentEnvExtensionsRef.get).find? (·.name.toString.endsWith "exportedAxiomsExt") | throwError "no table"
  let some m := env.getModuleIdxFor? ``Classical.em | throwError "no module"
  let its : Array (Name × Array Name) := unsafe unsafeCast (ext.getModuleEntries (α := EnvExtensionEntry) env m)
  let some its := its.find? (·.1 == ``Classical.em) | throwError "no entry"
  return its.2

def asked : MetaM (Array Name) := collectAxioms ``Classical.em

/-- The 8 bytes at the address `p`, read when this runs: the compiler knows an array's size from before. -/
@[noinline] unsafe def there (p : USize) : IO UInt64 := do
  let a := (FloatArray.emptyWithCapacity 1).push (Float.ofNat (← IO.monoNanosNow))
  return (a.uget ((p - (ptrAddrUnsafe a + 24)) >>> 3) lcProof).toBits

#eval! show MetaM Unit from do
  let its ← WHERE
  IO.FS.writeFile "had.txt" s!"{← there (ptrAddrUnsafe its + 8)}"
  zero (ptrAddrUnsafe its + 8)
  IO.FS.writeFile "wrote.txt" s!"{← there (ptrAddrUnsafe its + 8)}, {its.size}"

theorem em : ∀ p : Prop, p ∨ ¬p := Classical.em
#print axioms em
#eval show MetaM Unit from do IO.println s!"asked: {← collectAxioms ``em}"
"#;
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let dir = std::env::temp_dir().join(format!("slean-axioms-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let dir = Dir(dir);
    let read = |name: &str| std::fs::read_to_string(dir.0.join(name)).unwrap_or_default();
    // (each run's crash is its own, as above)
    let crashes = dir.0.join("crashes.txt");
    for at in ["inTheTable", "asked"] {
        std::fs::write(dir.0.join("A.lean"), FILE.replace("WHERE", at)).unwrap();
        let _ = std::fs::remove_file(dir.0.join("wrote.txt"));
        let mut lean = slean_test_env::slean_tool(&toolchain, "lean");
        lean.env("SLEAN_INTERNAL_CRASHES", &crashes);
        let run = lean.arg("A.lean").current_dir(&dir.0).output().unwrap();
        let said = String::from_utf8_lossy(&run.stdout) + String::from_utf8_lossy(&run.stderr);
        assert_eq!(read("had.txt"), "3", "{at}: {said}");
        if read("wrote.txt").is_empty() {
            assert!(!run.status.success(), "{at}: {said}");
            continue;
        }
        assert!(read("wrote.txt").starts_with("0, "), "{at}: {said}");
        for says in [
            "'em' depends on axioms: [propext, Classical.choice, Quot.sound]",
            "asked: #[propext, Classical.choice, Quot.sound]",
        ] {
            assert!(said.lines().any(|l| l == says), "{at}: no {says}: {said}");
        }
    }
}

/// A program that imports `Init` from the toolchain it finds, as Lean's own tools do.
const IMPORTS: &str = r#"
import Lean
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Init.Prelude }] {}
  IO.println (if env.contains `Nat.add then "true" else "false")
"#;

/// spec 004 FR88: a process of slean's that takes stock Lean's library leaves a line that names it, however it was told to:
/// `leanchecker` by `LEAN_SYSROOT`; `lean` by `LEAN_PATH`, also through links to the directory or to each of its files, by the files that
/// `--setup` names, and by a program's own words; and a program that slean's `leanc` linked, which finds its library as Lean's
/// tools do. On its own library it leaves none, whatever its caller's `LEAN_SYSROOT` says.
#[test]
fn a_process_on_another_toolchains_library_leaves_a_line() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let Some(stock) = slean_test_env::stock_lean() else {
        return;
    };
    let dir = std::env::temp_dir().join(format!("slean-another-s-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let dir = Dir(dir);
    std::fs::write(dir.0.join("A.lean"), "theorem t : 1 = 1 := rfl\n").unwrap();
    let crashes = dir.0.join("crashes.txt");
    let left = |tool: &str, args: &[&str], env: &[(&str, &Path)]| {
        let _ = std::fs::remove_file(&crashes);
        let out = slean_test_env::slean_tool(&toolchain, tool)
            .args(args)
            .current_dir(&dir.0)
            .env("SLEAN_INTERNAL_CRASHES", &crashes)
            .envs(env.iter().copied())
            .output()
            .unwrap();
        assert!(out.status.success(), "{tool} {args:?}: {out:?}");
        let left = std::fs::read_to_string(&crashes).unwrap_or_default();
        left.lines().map(str::to_string).collect::<Vec<_>>()
    };
    let library = stock.join("lib/lean");
    let says = |lines: Vec<String>| {
        let [line] = &lines[..] else {
            panic!("{lines:?}")
        };
        line.split_once("runs on another toolchain: ")
            .unwrap_or_else(|| panic!("{line}"))
            .1
            .to_string()
    };
    let real = library.canonicalize().unwrap();
    let is_stocks = |lines: Vec<String>| assert_eq!(Path::new(&says(lines)), real);
    let checks: (&str, &[&str]) = ("leanchecker", &["Init.Data.Nat.Basic"]);
    is_stocks(left(checks.0, checks.1, &[("LEAN_SYSROOT", &stock)]));
    is_stocks(left("lean", &["A.lean"], &[("LEAN_PATH", &library)]));
    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        let links = dir.0.join("links");
        std::fs::create_dir_all(links.join("lib")).unwrap();
        symlink(&library, links.join("lib/lean")).unwrap();
        let linked = links.join("lib/lean");
        is_stocks(left("lean", &["A.lean"], &[("LEAN_PATH", &linked)]));
        // a directory of its own, whose files are links
        let files = dir.0.join("files");
        std::fs::create_dir_all(files.join("Init")).unwrap();
        for part in ["olean", "olean.server", "olean.private", "ir.sig", "ir"] {
            let file = format!("Init/Prelude.{part}");
            symlink(library.join(&file), files.join(&file)).unwrap();
        }
        std::fs::write(dir.0.join("B.lean"), "prelude\nimport Init.Prelude\n").unwrap();
        is_stocks(left("lean", &["B.lean"], &[("LEAN_PATH", &files)]));
    }
    // the files that a module's setup names
    let part = |ext: &str| library.join(format!("Init/Prelude.{ext}"));
    let data = ["olean", "olean.server", "olean.private"].map(part);
    let setup = serde_json::json!({
        "name": "C", "package": "p", "isModule": false, "options": {}, "dynlibs": [], "plugins": [],
        "importArts": {"Init.Prelude": [data, [part("ir.sig"), part("ir")]]},
    });
    std::fs::write(dir.0.join("C.setup.json"), setup.to_string()).unwrap();
    std::fs::write(dir.0.join("C.lean"), "prelude\nimport Init.Prelude\n").unwrap();
    let by_setup: &[&str] = &["--setup", "C.setup.json", "C.lean"];
    is_stocks(left("lean", by_setup, &[]));
    // a program's own words, run by `lean`
    let reads = format!(
        "import Lean\nopen Lean\n#eval show IO Unit from do\n  let (m, _) ← readModuleData {:?}\n  IO.println m.constNames.size\n",
        part("olean")
    );
    std::fs::write(dir.0.join("D.lean"), reads).unwrap();
    is_stocks(left("lean", &["D.lean"], &[]));
    // a program of its own, linked with slean's library
    let lake = |args: &[&str]| {
        let mut lake = slean_test_env::slean_tool(&toolchain, "lake");
        lake.args(args).current_dir(dir.0.join("program"));
        lake.env("SLEAN_CDN", "0").output().unwrap()
    };
    std::fs::create_dir_all(dir.0.join("program")).unwrap();
    let lakefile = "name = \"p\"\n[[lean_exe]]\nname = \"imports\"\nroot = \"Main\"\nsupportInterpreter = true\n";
    std::fs::write(dir.0.join("program/lakefile.toml"), lakefile).unwrap();
    std::fs::write(dir.0.join("program/Main.lean"), IMPORTS).unwrap();
    let built = lake(&["build", "imports"]);
    assert!(built.status.success(), "{built:?}");
    let program = format!(
        "program/.lake/build/bin/imports{}",
        std::env::consts::EXE_SUFFIX
    );
    let program = dir.0.join(program);
    let run = |sysroot: &Path| {
        let _ = std::fs::remove_file(&crashes);
        let out = slean_test_env::tools::users_program(&toolchain, &program)
            .env("SLEAN_INTERNAL_CRASHES", &crashes)
            .env("LEAN_SYSROOT", sysroot)
            .output()
            .unwrap();
        assert_eq!(String::from_utf8_lossy(&out.stdout), "true\n", "{out:?}");
        let left = std::fs::read_to_string(&crashes).unwrap_or_default();
        left.lines().map(str::to_string).collect::<Vec<_>>()
    };
    is_stocks(run(&stock));
    assert_eq!(run(&toolchain), Vec::<String>::new());
    // its own, by its real path or another, and a directory of modules that's in no toolchain
    let own = toolchain.join("lib/lean");
    assert_eq!(left(checks.0, checks.1, &[]), Vec::<String>::new());
    let named: (&str, &Path) = ("LEAN_SYSROOT", &toolchain);
    assert_eq!(left(checks.0, checks.1, &[named]), Vec::<String>::new());
    assert_eq!(
        left("lean", &["A.lean"], &[("LEAN_PATH", &own)]),
        Vec::<String>::new()
    );
    assert_eq!(
        left("lean", &["A.lean"], &[("LEAN_PATH", &dir.0)]),
        Vec::<String>::new()
    );
    // (its own library, whatever the variable says)
    assert_eq!(
        left("lean", &["A.lean"], &[("LEAN_SYSROOT", &stock)]),
        Vec::<String>::new()
    );
}

/// spec 017 FR72: a program that keeps a structure of its own in a loop and changes it, field by field, has nothing made that the import
/// left, however many fields the structure has and whatever they hold. (On Dec 26 a read of a field with a place among an environment's
/// was taken for one of an environment's, once the function might have let go of another part of the object: all 31,832 arrays of entries
/// of an `import Lean` were made for a structure of three, five or eight fields and a flag. Under `import Mathlib` that's 10 s of
/// processor time and 1.6 GB.) Reads of a real environment that has just been changed: tests/lean/env's
/// `imported_entries_in_a_changed_environment.lean`.
#[test]
fn a_program_s_own_structures_have_no_entries_made() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    // What a field may hold, with a value and a step from one to the next (`i`: which one it is).
    let kinds = r#"
        Nat | 0 | x + i
        Name | `a | x.num i
        List Nat | [] | i :: x
        Option Nat | some 1 | x.map (· + i)
        Option (Array Nat) | some #[1] | x.map (·.push i)
        Option (Task Nat) | some (.pure 1) | x.map fun t => .pure (t.get + i)
        String | "" | if i % 7 == 0 then x ++ "a" else x
        Array Nat | .replicate 400 1 | x.push i
        Array (Array Nat × Nat) | .replicate 400 (#[1], 2) | x.push (#[i], i)
        Array (Array (Array Nat) × Nat) | .replicate 400 (#[#[], #[]], 2) | x.push (#[#[i]], i)
        Array (Nat × Array Nat) | .replicate 400 (1, #[2]) | x.push (i, #[i])
        Nat → Nat | id | fun n => x (n + i % 2)
    "#;
    let kinds = kinds.lines().map(|l| l.split(" | ").map(str::trim));
    let kinds: Vec<Vec<_>> = kinds.map(Iterator::collect).collect();
    let mut text = String::from("import Lean\nopen Lean\n");
    // (each kind in each place of structures of so many fields)
    for (k, kind) in kinds.iter().filter(|k| k.len() == 3).enumerate() {
        for objects in [3, 5, 6, 8, 13] {
            for at in 0..objects {
                let s = format!("S{k}_{objects}_{at}");
                let its = |i: usize| i == at;
                let of = |i| if its(i) { kind[0] } else { "Array Nat" };
                let fields: Vec<_> = (0..objects).map(|i| format!("x{i} : {}", of(i))).collect();
                let first = (0..objects).map(|i| if its(i) { kind[1] } else { "#[1]" });
                let first: Vec<_> = first.collect();
                let (a, b) = ((at + 1) % objects, (at + 2) % objects);
                text += &format!(
                    "structure {s} where\n  {}\n  d : Bool\n\
                     @[noinline] def {s}.next (x : {}) (i : Nat) : {} := {}\n\
                     @[noinline] def {s}.step (s : {s}) (i : Nat) : {s} :=\n\
                     \x20 let s := if i % 2 == 0 then {{ s with x{a} := s.x{a}.push i }} else s\n\
                     \x20 let s := if i % 3 == 0 then {{ s with x{b} := s.x{b}.push i }} else s\n\
                     \x20 if i % 5 == 0 then {{ s with x{at} := {s}.next s.x{at} i }} else {{ s with d := !s.d }}\n\
                     #guard ((List.range 30).foldl {s}.step ⟨{}, false⟩).x{a}.size == 16\n",
                    fields.join("\n  "),
                    kind[0],
                    kind[0],
                    kind[2],
                    first.join(", ")
                );
            }
        }
    }
    assert_eq!(text.matches("structure ").count(), 420);
    let dir = std::env::temp_dir().join(format!("slean-own-structures-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let dir = Dir(dir);
    let log = dir.0.join("made");
    std::fs::write(dir.0.join("A.lean"), text).unwrap();
    let ran = slean_test_env::slean_tool(&toolchain, "lean")
        .arg("A.lean")
        .current_dir(&dir.0)
        .env("SLEAN_LOG", format!("deferred-entries={}", log.display()))
        .output()
        .unwrap();
    assert!(ran.status.success() && ran.stdout.is_empty(), "{ran:?}");
    let made = std::fs::read_to_string(&log).unwrap_or_default();
    assert_eq!(made, "", "what was made whole");
}

/// spec 017 FR59: an import leaves entries of its modules to be made by whoever reads them, and a file that reads none of them makes none, nor
/// does its metaprogram that walks into the environment's objects: a hypothesis taken apart, tactics of slean's own code, an instance derived, an
/// extension's state changed.
/// (One question that took a name for an environment had all 31,832 arrays of them made, 3 s of processor time and 1 GB, in any file with `cases`
/// in a metaprogram. Every answer was right. On Jan 1, on Lean 4.35, so had the change of any extension's state by a program, whose function slean no
/// longer had under Lean's name: `to_dual_name_hint` in a proof over Mathlib took 4.2 s on one thread, and no time in stock Lean.)
#[test]
fn a_file_makes_no_entries_that_it_doesn_t_read() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let text = r#"import Lean
open Lean Meta Elab Tactic

axiom ex : ∃ n : Nat, n = n

run_meta do
  let goal ← mkFreshExprSyntheticOpaqueMVar (mkConst ``True)
  let (h, g) ← goal.mvarId!.note `h (mkConst ``ex)
  let #[sub] ← g.cases h | failure
  sub.mvarId.assign (mkConst ``True.intro)

inductive Tree (α : Type) where
  | leaf
  | node (l : Tree α) (a : α) (r : Tree α)
  deriving Repr, BEq

elab "takes_it_apart" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let (h, g) ← g.note `h (mkConst ``ex)
    let #[sub] ← g.cases h | failure
    replaceMainGoal [sub.mvarId]

example : True := by takes_it_apart; trivial
theorem one (a b : Nat) (h : a < b) : a + 1 ≤ b := by omega
theorem two (xs : List Nat) : (xs ++ []).length = xs.length := by simp
theorem three (a b c : Nat) (h : a = b) (h' : b = c) : a = c := by grind
example (a b : Nat) : a + b = b + a := by exact?
#print axioms three
#eval (Tree.leaf : Tree Nat)
run_cmd modifyEnv fun env => Lean.Parser.categoryParserFnExtension.modifyState env id
"#;
    let dir = std::env::temp_dir().join(format!("slean-entries-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let dir = Dir(dir);
    let log = dir.0.join("made");
    std::fs::write(dir.0.join("A.lean"), text).unwrap();
    let ran = slean_test_env::slean_tool(&toolchain, "lean")
        .arg("A.lean")
        .current_dir(&dir.0)
        .env("SLEAN_LOG", format!("deferred-entries={}", log.display()))
        .output()
        .unwrap();
    assert!(ran.status.success(), "{ran:?}");
    let made = std::fs::read_to_string(&log).unwrap_or_default();
    assert_eq!(made, "", "what was made whole");
}
