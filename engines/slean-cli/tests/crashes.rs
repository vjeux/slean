//! A process of slean's that crashes leaves a line in the file that `SLEAN_INTERNAL_CRASHES` names (spec 004 FR86), and one
//! that writes into what an import built crashes (spec 003 FR33). On slean's toolchain.

use std::path::{Path, PathBuf};
use std::process::Command;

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
    let out = Command::new(toolchain.join("bin/lean"))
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
    assert_eq!(code, None, "a signal ends it");
    assert!(left[0].contains("A.lean: stack overflow"), "{left:?}");

    assert_eq!(run("example : False := trivial\n"), (Some(1), vec![]));
    assert_eq!(run("#eval (#[] : Array Nat)[1]!\n"), (Some(0), vec![]));
}

/// spec 003 FR33: what an import built of Lean's library can't be written, a constant and its parts (on Lean v4.37.0 the maps
/// that have their names are tries built when first asked for, which stay open): a file that writes there ends its process, though it writes only what was there, and on Linux it says why. One that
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
    ] {
        std::fs::write(&file, FILE.replace("WHERE", at)).unwrap();
        let _ = std::fs::remove_file(&steps);
        let mut lean = Command::new(toolchain.join("bin/lean"));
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
