//! spec 017 FR54, FR72: a snapshot that `lean --incr-save` saves in a process with native code of its own. There an import leaves what extensions have to whoever reads it, at places in the files' memory, and
//! the snapshot says of each of these which row of which file it is, as it does in any other process.

use std::path::{Path, PathBuf};
use std::process::Command;

/// A directory of the test's own, gone when it drops.
struct Dir(PathBuf);

impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

const DEP: &str = "\
@[simp] def twice (n : Nat) := n + n
instance : Inhabited (Nat → Nat) := ⟨twice⟩
@[specialize] def both (f : Nat → Nat) (n : Nat) : Nat := f (f n)
def four (n : Nat) := both (· + n) (n + n)
";
const FILE: &str = "\
import Dep
@[extern \"own_number\"] opaque own : Nat → Nat
def six (n : Nat) := both (· + n) (four n)
theorem t : twice 2 = 4 := by simp
#eval six 2
#eval (default : Nat → Nat) 3
#print axioms t
";

/// What `lean` ends with in the directory `dir`, and what it says.
fn run(lean: &Path, dir: &Path, args: &[&str]) -> (Option<i32>, String) {
    let out = Command::new(lean)
        .args(args)
        .current_dir(dir)
        .env("LEAN_PATH", ".")
        .output()
        .unwrap();
    let said = String::from_utf8_lossy(&out.stdout) + String::from_utf8_lossy(&out.stderr);
    (out.status.code(), said.into_owned())
}

/// Each snapshot, saved with the library loaded and without, is as large as the other one within a quarter, and a run with the library and one without go on from either, after an edit, too, and say what a run from
/// nothing says.
#[test]
fn a_snapshot_is_the_same_beside_a_library() {
    let Some(slean) = slean_test_env::slean_toolchain() else {
        return;
    };
    let dir = std::env::temp_dir().join(format!("slean-snapshots-library-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let (dir, lean) = (Dir(dir), slean.join("bin/lean"));
    let write = |name: &str, text: &str| std::fs::write(dir.0.join(name), text).unwrap();
    write("Dep.lean", DEP);
    write("A.lean", FILE);
    write(
        "own.c",
        "#include <lean/lean.h>\nLEAN_EXPORT lean_obj_res own_number(lean_obj_arg n) { return n; }\n",
    );
    let built = run(&lean, &dir.0, &["-o", "Dep.olean", "Dep.lean"]);
    assert_eq!(built, (Some(0), String::new()));
    let library = [
        "-shared",
        "-fPIC",
        "-DLEAN_EXPORTING",
        "-o",
        "own.so",
        "own.c",
    ];
    let cc = run(&slean.join("bin/leanc"), &dir.0, &library);
    assert_eq!(cc.0, Some(0), "{}", cc.1);

    let with = ["--load-dynlib=./own.so"];
    let says = run(&lean, &dir.0, &["A.lean"]);
    assert!(
        says.0 == Some(0) && says.1.starts_with("12\n6\n"),
        "{}",
        says.1
    );
    let args = |library: bool, more: &[&'static str]| {
        let library = with.iter().copied().filter(|_| library);
        library.chain(more.iter().copied()).collect::<Vec<_>>()
    };
    for (library, save) in [(true, "--incr-save=with"), (false, "--incr-save=without")] {
        let saved = run(&lean, &dir.0, &args(library, &[save, "A.lean"]));
        assert_eq!(saved, says, "{save}");
    }
    let size = |name| std::fs::metadata(dir.0.join(name)).unwrap().len();
    let [a, b] = ["with", "without"].map(size);
    assert!(a.abs_diff(b) < a.min(b) / 4, "{a} and {b} bytes");
    for edited in [false, true] {
        if edited {
            write("A.lean", &FILE.replace("#eval six 2", "#eval six 3"));
        }
        let says = run(&lean, &dir.0, &["A.lean"]);
        for load in ["--incr-load=with", "--incr-load=without"] {
            for library in [true, false] {
                let goes_on = run(&lean, &dir.0, &args(library, &[load, "A.lean"]));
                assert_eq!(
                    goes_on, says,
                    "{load}, the library: {library}, edited: {edited}"
                );
            }
        }
    }
}
