//! spec 017 FR74: what a program does with a module whose own file was damaged after it was built. On slean's toolchain.

use slean_pack::form::changed::Apart;
use std::path::{Path, PathBuf};

/// A directory of the test's own, gone when it drops.
struct Dir(PathBuf);

impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// How many numbers the function `many` lists: its code fills pieces of the file that nobody else has a row in.
const MANY: usize = 2500;

/// How `lean` ends in `dir` with `args`, modules being in `path`, and what it says, both streams.
fn lean(toolchain: &Path, dir: &Path, path: &Path, args: &[&str]) -> (Option<i32>, String) {
    let ran = slean_test_env::slean_tool(toolchain, "lean")
        .args(args)
        .current_dir(dir)
        .env("LEAN_PATH", path)
        // (one that crashes is this test's failure alone)
        .env("SLEAN_INTERNAL_CRASHES", dir.join("crashes.txt"))
        .output()
        .unwrap();
    let said = [ran.stdout, ran.stderr].concat();
    (ran.status.code(), String::from_utf8(said).unwrap())
}

/// Each piece of a module's own file damaged by itself, one bit in the middle of it, and files that run the module's functions: one called by the file's own code, one that a function of
/// Lean's library calls, and both in a task, where nobody takes an error. Each ends as with the right file, or with exit code 1 and an error that names the file. (The interpreter
/// reads a function's code when it first runs. What it couldn't read ended `lean` with a signal, and nobody was told which file it was.)
#[test]
fn a_damaged_module_is_an_error_that_names_its_file() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let dir = std::env::temp_dir().join(format!("slean-damaged-modules-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let dir = Dir(dir);
    let numbers: Vec<String> = (0..MANY).map(|i| format!("n + {i}")).collect();
    let module = format!(
        "set_option maxRecDepth 100000 in\n@[noinline] def many (n : Nat) : Array Nat := #[{}]\n\
         def few (n : Nat) : Nat := (many n).size\n",
        numbers.join(", ")
    );
    std::fs::write(dir.0.join("A.lean"), module).unwrap();
    let made = lean(&toolchain, &dir.0, &dir.0, &["-o", "A.slean", "A.lean"]);
    assert_eq!(made, (Some(0), String::new()));
    let uses = [
        ("Called.lean", "few 1"),
        ("Mapped.lean", "([1, 2].map few).length"),
        ("Task.lean", "(Task.spawn fun _ => few 3).get"),
        (
            "MappedInATask.lean",
            "(Task.spawn fun _ => ([1, 2].map few).length).get",
        ),
    ];
    let right = uses.map(|(file, what)| {
        std::fs::write(dir.0.join(file), format!("import A\n#eval {what}\n")).unwrap();
        let ran = lean(&toolchain, &dir.0, &dir.0, &[file]);
        assert_eq!(ran.0, Some(0), "{ran:?}");
        ran
    });
    let whole = std::fs::read(dir.0.join("A.slean")).unwrap();
    let places = Apart::of(&whole).expect("a file of slean's").places();
    assert!(places.len() > 10, "{places:?}");
    // (how many of them only the interpreter reads: else this asks nothing of it)
    let late = std::sync::atomic::AtomicUsize::new(0);
    let damaged = |i: usize, piece: &std::ops::Range<usize>| {
        let path = dir.0.join(format!("piece-{i}"));
        std::fs::create_dir(&path).unwrap();
        let (file, mut changed) = (path.join("A.slean"), whole.clone());
        changed[piece.start + piece.len() / 2] ^= 1;
        std::fs::write(&file, &changed).unwrap();
        for ((name, _), right) in uses.iter().zip(&right) {
            let ran = lean(&toolchain, &dir.0, &path, &[name]);
            let error = format!("error: failed to read '{}': ", file.display());
            let is_told = ran.0 == Some(1) && ran.1.contains(&error);
            assert!(
                ran == *right || is_told,
                "{name}, the bytes {piece:?}: {ran:?}"
            );
            // (an import says where in the importing file it was)
            if ran.1.starts_with("error: ") {
                late.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            }
        }
    };
    std::thread::scope(|s| {
        for (i, piece) in places.iter().enumerate() {
            let damaged = &damaged;
            s.spawn(move || damaged(i, piece));
        }
    });
    assert!(late.into_inner() > 0);
}
