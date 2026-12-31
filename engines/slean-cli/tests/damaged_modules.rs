//! spec 017 FR74: what a program does with a module whose own file was damaged after it was built. On slean's toolchain.

use slean_pack::form::changed::Apart;
use std::path::{Path, PathBuf};

/// A directory of the test's own, gone when it drops.
struct Dir(PathBuf);

impl Dir {
    /// One with the module `A`, built: the function `many`, whose code is long, and `more`.
    fn with_a_module(toolchain: &Path, name: &str, more: &str) -> Dir {
        let name = format!("slean-damaged-modules-{name}-{}", std::process::id());
        let dir = std::env::temp_dir().join(name);
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let dir = Dir(dir);
        let numbers: Vec<String> = (0..MANY).map(|i| format!("n + {i}")).collect();
        let module = format!(
            "set_option maxRecDepth 100000 in\n@[noinline] def many (n : Nat) : Array Nat := #[{}]\n{more}",
            numbers.join(", ")
        );
        std::fs::write(dir.0.join("A.lean"), module).unwrap();
        let made = lean(toolchain, &dir.0, &dir.0, &["-o", "A.slean", "A.lean"]);
        assert_eq!(made, (Some(0), String::new()));
        dir
    }

    /// `A`'s file with one bit changed in the middle of each of its pieces, one after the other, each in a directory of its own.
    fn damaged(&self) -> Vec<PathBuf> {
        let whole = std::fs::read(self.0.join("A.slean")).unwrap();
        let places = Apart::of(&whole).expect("a file of slean's").places();
        assert!(places.len() > 10, "{places:?}");
        let one = |(i, piece): (usize, &std::ops::Range<usize>)| {
            let path = self.0.join(format!("piece-{i}"));
            std::fs::create_dir(&path).unwrap();
            let mut changed = whole.clone();
            changed[piece.start + piece.len() / 2] ^= 1;
            std::fs::write(path.join("A.slean"), &changed).unwrap();
            path
        };
        places.iter().enumerate().map(one).collect()
    }
}

/// Whether `ran` ended as a run that can't read the file of `A` in `path`.
fn is_told(ran: &(Option<i32>, String), path: &Path) -> bool {
    let file = path.join("A.slean");
    let error = format!("error: failed to read '{}': ", file.display());
    ran.0 == Some(1) && ran.1.contains(&error)
}

impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// How many numbers the function `many` lists: its code fills pieces of the file that nobody else has a row in.
const MANY: usize = 2500;

/// How `lean` ends in `dir` with `args`, modules being in `path`, and what it says, both streams.
fn lean(toolchain: &Path, dir: &Path, path: &Path, args: &[&str]) -> (Option<i32>, String) {
    lean_with(toolchain, dir, path, args, &[])
}

/// The same with these variables, too.
fn lean_with(
    toolchain: &Path,
    dir: &Path,
    path: &Path,
    args: &[&str],
    variables: &[(&str, &str)],
) -> (Option<i32>, String) {
    let ran = slean_test_env::slean_tool(toolchain, "lean")
        .args(args)
        .current_dir(dir)
        .env("LEAN_PATH", path)
        // (one that crashes is this test's failure alone)
        .env("SLEAN_INTERNAL_CRASHES", dir.join("crashes.txt"))
        .envs(variables.iter().copied())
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
    let dir = Dir::with_a_module(
        &toolchain,
        "called",
        "def few (n : Nat) : Nat := (many n).size\n",
    );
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
    // (how many of them only the interpreter reads: else this asks nothing of it)
    let late = std::sync::atomic::AtomicUsize::new(0);
    let with = |path: &Path| {
        for ((name, _), right) in uses.iter().zip(&right) {
            let ran = lean(&toolchain, &dir.0, path, &[name]);
            let is_fine = ran == *right || is_told(&ran, path);
            assert!(is_fine, "{name}, {}: {ran:?}", path.display());
            // (an import says where in the importing file it was)
            if ran.1.starts_with("error: ") {
                late.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            }
        }
    };
    std::thread::scope(|s| {
        for path in dir.damaged() {
            let with = &with;
            s.spawn(move || with(&path));
        }
    });
    assert!(late.into_inner() > 0);
}

/// spec 015 FR128: threads that have nothing else to do read the code of what an import evaluates ahead of it, an initializer's here, and of all that this names. A file that can't be read is said by
/// the import that needs it, and by nobody else. So the run ends as with one thread, which reads nothing ahead: with an error where the initializer comes to the damaged piece, and else as with the
/// right file, whoever came to that piece before.
#[test]
fn a_damaged_piece_that_an_import_does_not_need_ends_nothing() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    // (it waits so long that whoever reads ahead of it is through by then)
    let made = "initialize size : Nat ← do\n  IO.sleep 400\n  return if (← IO.getEnv \"SIZE\").isSome then (many 1).size else 7\n\
        syntax \"more! \" term : term\nmacro_rules | `(more! $t) => `($t + 0)\n";
    let dir = Dir::with_a_module(&toolchain, "ahead", made);
    std::fs::write(dir.0.join("Uses.lean"), "import A\n#eval more! size\n").unwrap();
    let run = |path: &Path, needs: bool, threads: &str| {
        let log = path.join(format!("log-{needs}-{threads}"));
        let to = format!("env-loader={}", log.display());
        let mut variables = vec![("SLEAN_LOG", to.as_str()), ("LEAN_NUM_THREADS", threads)];
        variables.extend(needs.then_some(("SIZE", "1")));
        let ran = lean_with(&toolchain, &dir.0, path, &["Uses.lean"], &variables);
        let log = std::fs::read_to_string(log).unwrap_or_default();
        (ran, log.contains("code isn't read ahead"))
    };
    let right = [false, true].map(|needs| run(&dir.0, needs, "4"));
    assert_eq!(right[0], ((Some(0), "7\n".to_string()), false));
    assert_eq!(right[1], ((Some(0), format!("{MANY}\n")), false));
    // (in how many of them somebody came to what the initializer didn't: else this asks nothing)
    let not_needed = std::sync::atomic::AtomicUsize::new(0);
    let with = |path: &Path| {
        let of = path.display();
        let [(ran, met), (needs, _)] = [false, true].map(|needs| run(path, needs, "4"));
        let alone = [false, true].map(|needs| run(path, needs, "1").0);
        for ((ran, alone), (right, _)) in [&ran, &needs].into_iter().zip(&alone).zip(&right) {
            assert!(ran == right || is_told(ran, path), "{of}: {ran:?}");
            assert_eq!(ran, alone, "{of}: with four threads, and with one");
        }
        if ran == right[0].0 && met {
            assert!(is_told(&needs, path), "{of}: {needs:?}");
            not_needed.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        }
    };
    std::thread::scope(|s| {
        for path in dir.damaged() {
            let with = &with;
            s.spawn(move || with(&path));
        }
    });
    assert!(not_needed.into_inner() > 0);
}
