//! spec 043 FR16: `lake build` leaves no compiled code made from another version of an import,
//! through the toolchain's `lake` and `lean` (`cargo xtask slean`); skipped, with a note, when the
//! toolchain is not built.

use std::path::{Path, PathBuf};
use std::process::Command;

fn toolchain() -> Option<PathBuf> {
    let bin = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../target/slean-toolchain/bin");
    bin.join("lake").exists().then_some(bin)
}

/// Runs `program` of the toolchain `bin` in `dir`: whether it succeeded, and what it printed.
fn run(bin: &Path, dir: &Path, program: &str, args: &[&str]) -> (bool, String) {
    let path = format!(
        "{}:{}",
        bin.display(),
        std::env::var("PATH").unwrap_or_default()
    );
    let out = Command::new(bin.join(program))
        .args(args)
        .current_dir(dir)
        .env("PATH", path)
        .env("XDG_CACHE_HOME", dir.join("cache"))
        .env_remove("LEAN_SYSROOT")
        .env_remove("LEAN_PATH")
        .output()
        .unwrap_or_else(|e| panic!("{program}: {e}"));
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    (out.status.success(), text)
}

/// `M2`'s compiled code folds `8 + v1` with the value `v1` has in `M1`, which `v0`, two modules
/// away, decides. After an edit of `v0`, a build must compile `M2` again: kept, its code answered
/// 27 where its definition is 26, and `native_decide` proved `False` from the two.
#[test]
fn a_value_folded_into_an_importers_code_is_not_kept() {
    let Some(bin) = toolchain() else {
        eprintln!("skipped: no target/slean-toolchain/bin/lake (`cargo xtask slean`)");
        return;
    };
    let dir = std::env::temp_dir().join(format!("slean-stale-code-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("Co")).unwrap();
    let write = |file: &str, text: &str| std::fs::write(dir.join(file), text).unwrap();
    write(
        "lakefile.toml",
        "name = \"co\"\ndefaultTargets = [\"Co\"]\n[[lean_lib]]\nname = \"Co\"\nglobs = [\"Co.+\"]\n",
    );
    write("Co/M0.lean", "def v0 : Nat := 10\n");
    write("Co/M1.lean", "import Co.M0\ndef v1 : Nat := 9 + v0\n");
    write("Co/M2.lean", "import Co.M1\ndef v2 : Nat := 8 + v1\n");
    write("Value.lean", "import Co.M2\n#eval v2\n");
    write(
        "False.lean",
        "import Co.M2\n\
         theorem defined : v2 = 26 := rfl\n\
         theorem compiled : v2 = 27 := by native_decide\n\
         theorem boom : False := absurd (defined.symm.trans compiled) (by decide)\n",
    );
    let (ok, text) = run(&bin, &dir, "lake", &["build"]);
    assert!(ok, "the first build: {text}");
    assert_eq!(
        run(&bin, &dir, "lake", &["env", "lean", "Value.lean"]),
        (true, "27\n".to_owned())
    );
    write("Co/M0.lean", "def v0 : Nat := 9\n");
    let (ok, text) = run(&bin, &dir, "lake", &["build"]);
    assert!(ok, "the build after the edit: {text}");
    assert_eq!(
        run(&bin, &dir, "lake", &["env", "lean", "Value.lean"]),
        (true, "26\n".to_owned()),
        "the compiled code after the edit"
    );
    let (accepted, text) = run(&bin, &dir, "lake", &["env", "lean", "False.lean"]);
    assert!(!accepted, "a proof of False was accepted: {text}");
    // `native_decide` ran the new code, which answers 26.
    assert!(
        text.contains("evaluated that the proposition\n  v2 = 27\nis false"),
        "refused for another reason: {text}"
    );
    let _ = std::fs::remove_dir_all(&dir);
}
