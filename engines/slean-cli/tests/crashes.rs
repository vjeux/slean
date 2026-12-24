//! spec 004 FR86: a process of slean's that crashes leaves a line in the file that `SLEAN_INTERNAL_CRASHES` names. On
//! slean's toolchain.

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
