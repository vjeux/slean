//! Step 113 (spec 031 FR129): a target that runs at every build sees the world as it is at each. When
//! nothing it was seen to read changed, slean's `lake build` prints its last output again instead of
//! running, so the run has to know all a target read. Each way a target has to read or change the world
//! gets a workspace of its own, built with stock Lake and slean before and after the world changes: once as
//! a target of the built package, and twice of a dependency, an edit before every build of the package or of
//! the dependency.
//!
//! From adversarial-tests' program of 43 such ways (Dec 22 2026: 15 gave an old answer), and those that
//! a reading of the runtime's own functions added.

use slean_oracle::toolchain::users_command;
use std::path::Path;
use std::process::{Command, Stdio};
use std::time::Duration;

/// What the builds of a way must do.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Must {
    /// Print what stock Lake's print, slean's second build that finds nothing changed from its plan: what
    /// the target read is something a plan holds.
    Keep,
    /// The same, of what no build of this check finds changed.
    KeepStill,
    /// Print what stock Lake's print.
    Match,
    /// The same, of what no build of this check finds changed.
    MatchStill,
    /// Run the target: what it reads moves by itself, in stock Lake's builds too.
    Run,
}
use Must::{Keep, KeepStill, Match, MatchStill, Run};

/// The ways: a name, what must come of it, and the `IO String` that reads.
const READS: &[(&str, Must, &str)] = &[
    // What a plan holds.
    ("a file", Keep, "IO.FS.readFile \"file.txt\""),
    (
        "a file's lines",
        Keep,
        "return toString (← IO.FS.lines \"file.txt\")",
    ),
    (
        "a file, through its handle",
        Keep,
        "do let h ← IO.FS.Handle.mk \"file.txt\" .read; let a ← h.getLine; h.rewind; return a ++ (← h.readToEnd)",
    ),
    (
        "a file's size",
        Keep,
        "return toString (← FilePath.metadata \"file.txt\").byteSize",
    ),
    (
        "a link's own size",
        Keep,
        "return toString (← FilePath.symlinkMetadata \"link\").byteSize",
    ),
    (
        "a directory's entries",
        Keep,
        "return toString ((← FilePath.readDir \"dir\").map (·.path)).size",
    ),
    (
        "a tree",
        Keep,
        "return toString (← FilePath.walkDir \"dir\").size",
    ),
    (
        "whether a file is there",
        Keep,
        "return toString [← FilePath.pathExists \"new.txt\", ← FilePath.isDir \"dir/b\"]",
    ),
    (
        "what's below nothing, or a file",
        Keep,
        "do try IO.FS.readFile \"flag/inner\" catch e => return (toString e).replace \"\\n\" \" \"",
    ),
    (
        "a file of a module that's built later",
        Keep,
        "return toString (← FilePath.pathExists \"other/.lake/build/lib/lean/Q/B.olean\")",
    ),
    (
        "a real path",
        Keep,
        "return (← IO.FS.realPath \"link\").fileName.getD \"\"",
    ),
    (
        "a variable",
        Keep,
        "return toString (← IO.getEnv \"ADV_ONE\")",
    ),
    (
        "the working directory",
        KeepStill,
        "return (← IO.currentDir).fileName.getD \"\"",
    ),
    (
        "the program",
        KeepStill,
        "return (← IO.appPath).fileName.getD \"\"",
    ),
    (
        "a directory made again",
        KeepStill,
        "do IO.FS.createDirAll \"made/again\"; return toString (← FilePath.isDir \"made/again\")",
    ),
    (
        "git's head",
        Keep,
        "do let o ← IO.Process.output { cmd := \"git\", args := #[\"rev-parse\", \"HEAD\"] }; return o.stdout ++ o.stderr",
    ),
    (
        "the search path",
        KeepStill,
        "return toString (← Lean.searchPathRef.get).length",
    ),
    (
        "a message to standard error",
        KeepStill,
        "dbgTrace \"traced\" fun _ => return \"traced\"",
    ),
    // What stock Lake's builds see change with it.
    (
        "when a file was last read",
        Match,
        "do let m ← FilePath.metadata \"quiet.txt\"; return toString (compare m.accessed m.modified).isGT",
    ),
    (
        "a file read later",
        Match,
        "do let h ← IO.FS.Handle.mk \"file.txt\" .read; IO.sleep 30; h.readToEnd",
    ),
    (
        "the environment",
        Match,
        "return toString ((← UV.System.osEnviron).toList.filter fun (k, _) => k.startsWith \"ADV_\")",
    ),
    (
        "a variable, by libuv",
        Match,
        "return toString (← UV.System.osGetenv \"ADV_ONE\")",
    ),
    (
        "the time zone",
        Match,
        "return toString (repr (← Std.Time.Database.defaultGetLocalZoneRules).initialLocalTimeType)",
    ),
    (
        "the temporary directory",
        Match,
        "return toString (← UV.System.osTmpdir)",
    ),
    // (what a pack of slean's stands for, spec 017 FR45, is in no directory that a plan could look at again)
    (
        "a directory of Lean's own library",
        MatchStill,
        "do let of := ((← IO.appDir).parent.getD \"\") / \"lib\" / \"lean\" / \"Init\"; return toString [(← of.readDir).size, (← of.walkDir).size]",
    ),
    ("standard input", Match, "do (← IO.getStdin).getLine"),
    (
        "whether standard input is a terminal",
        MatchStill,
        "return toString (← (← IO.getStdin).isTty)",
    ),
    (
        "a file of slean's cache",
        Match,
        "do let cache ← IO.getEnv \"XDG_CACHE_HOME\"; IO.FS.readFile (FilePath.mk (cache.getD \"\") / \"slean\" / \"note.txt\")",
    ),
    (
        "a program's output",
        Match,
        "do let o ← IO.Process.output { cmd := \"cat\", args := #[\"file.txt\"] }; return o.stdout",
    ),
    (
        "git's status",
        Match,
        "do let o ← IO.Process.output { cmd := \"git\", args := #[\"status\", \"--short\", \"file.txt\", \"new.txt\"] }; return o.stdout ++ o.stderr",
    ),
    (
        "the head of a repository git is told of",
        Match,
        "do let o ← IO.Process.output { cmd := \"git\", args := #[\"rev-parse\", \"HEAD\"], env := #[(\"GIT_DIR\", some \"other/.git\")] }; return o.stdout ++ o.stderr",
    ),
    (
        "git, which prints by itself",
        MatchStill,
        "do let c ← IO.Process.spawn { cmd := \"git\", args := #[\"rev-parse\", \"HEAD\"] }; return toString (← c.wait)",
    ),
    (
        "another program called git",
        Match,
        "do let o ← IO.Process.output { cmd := \"./git\", args := #[\"rev-parse\", \"HEAD\"], cwd := some \"other\" }; return o.stdout ++ o.stderr",
    ),
    (
        "the hash of a file of slean's cache",
        Match,
        "do let cache ← IO.getEnv \"XDG_CACHE_HOME\"; return toString (← computeBinFileHash (FilePath.mk (cache.getD \"\") / \"slean\" / \"note.txt\"))",
    ),
    // What a target changes, or finds it can't.
    (
        "a file removed when it is there",
        Match,
        "do try IO.FS.removeFile \"flag\"; return \"removed\" catch _ => return \"none\"",
    ),
    (
        "a file renamed when it is there",
        Match,
        "do try IO.FS.rename \"flag\" \"flag2\"; return \"renamed\" catch _ => return \"none\"",
    ),
    (
        "a directory made where it can be",
        Match,
        "do try IO.FS.createDir \"later/sub\"; return \"made\" catch _ => return \"not made\"",
    ),
    (
        "a file written where it can be",
        Match,
        "do try IO.FS.writeFile \"later/out\" \"1\"; return \"written\" catch _ => return \"not written\"",
    ),
    (
        "a line written to a device",
        MatchStill,
        "do IO.FS.writeFile \"/dev/stderr\" \"a line of its own\\n\"; return \"written\"",
    ),
    (
        "a lock",
        MatchStill,
        "do let h ← IO.FS.Handle.mk \"file.txt\" .read; return toString (← h.tryLock)",
    ),
    (
        "the machine",
        MatchStill,
        "return s!\"{← UV.System.osGetHostname} {(← UV.System.osUname).sysname} {(← UV.System.osGetPasswd).username}\"",
    ),
    (
        "the process's place",
        MatchStill,
        "return s!\"{(FilePath.mk (← UV.System.cwd)).fileName} {(FilePath.mk (← UV.System.exePath)).fileName} {← UV.System.osGetPriority 0}\"",
    ),
    // What moves by itself.
    (
        "the time",
        Run,
        "return toString (← Std.Time.Timestamp.now).toNanosecondsSinceUnixEpoch.val",
    ),
    ("the clock, in ms", Run, "return toString (← IO.monoMsNow)"),
    (
        "the clock, in ns",
        Run,
        "return toString (← IO.monoNanosNow)",
    ),
    (
        "the clock, by libuv",
        Run,
        "return s!\"{← UV.System.uptime} {← UV.System.hrtime}\"",
    ),
    (
        "a random number",
        Run,
        "return toString (← IO.rand 0 1000000000)",
    ),
    (
        "random bytes",
        Run,
        "return toString (← IO.getRandomBytes 4)",
    ),
    (
        "random bytes, by libuv",
        Run,
        "do let p ← UV.System.random 4; match ← IO.wait p.result! with | .ok b => return toString b | .error e => throw e",
    ),
    (
        "free memory",
        Run,
        "return s!\"{← UV.System.freeMemory} {← UV.System.availableMemory}\"",
    ),
    (
        "what the process used",
        Run,
        "return s!\"{(← UV.System.getrusage).userTime} {(← UV.System.cpuInfo).size}\"",
    ),
    (
        "the process's number",
        Run,
        "return s!\"{← IO.Process.getPID} {← UV.System.osGetPid} {← UV.System.osGetPpid} {← IO.getTID}\"",
    ),
    (
        "a file the kernel makes up",
        Run,
        "IO.FS.readFile \"/proc/uptime\"",
    ),
    (
        "the hash of a file the kernel makes up",
        Run,
        "return toString (← computeBinFileHash \"/proc/uptime\")",
    ),
    (
        "one a link leads to",
        Run,
        "do let h ← IO.FS.Handle.mk \"uptime\" .read; h.getLine",
    ),
    (
        "a device",
        Run,
        "do let h ← IO.FS.Handle.mk \"/dev/urandom\" .read; return toString (← h.read 4)",
    ),
    (
        "where the program's code lies, as a panic prints it",
        Run,
        "return toString (panic! \"no such number\" : Nat)",
    ),
    (
        "an object's address",
        Run,
        "return addressOf (toString (← IO.getEnv \"ADV_ONE\"))",
    ),
];

/// What each workspace's configuration starts with: `address` for the last way above.
const HEAD: &str = "import Lake\nimport Std.Internal.UV\nimport Std.Time\nopen Lake DSL System Std.Internal\npackage p\nunsafe def address (s : String) : String := toString (ptrAddrUnsafe s)\n@[implemented_by address] opaque addressOf (s : String) : String\n";

/// The configuration of a package whose target `t` runs at every build and prints what `reads` gives.
fn lakefile(reads: &str) -> String {
    format!(
        "{HEAD}def reads : IO String := {reads}\n@[default_target] target t : Unit := Job.async do\n  let r ← (try reads catch _ => pure \"an error\" : IO String)\n  logInfo s!\"read: {{r.trimAscii}}\"\n"
    )
}

/// Runs `lake args` in `dir`, `input` its standard input: its outcome, comparable between the two sides.
fn build(
    lake: &Path,
    dir: &Path,
    args: &[&str],
    env: &[(&str, &str)],
    input: &str,
) -> Result<(i32, Vec<String>), String> {
    use std::io::Write as _;
    let at = |e: std::io::Error| format!("{}: {e}", lake.display());
    let mut child = users_command(lake)
        .args(args)
        .current_dir(dir)
        .env("SLEAN_CDN", "0")
        .envs(env.iter().copied())
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(at)?;
    if let Some(mut i) = child.stdin.take() {
        // (a target that reads none closes it)
        let _ = i.write_all(input.as_bytes());
    }
    let o = child.wait_with_output().map_err(at)?;
    let outcome = super::Outcome {
        code: o.status.code().unwrap_or(-1),
        out: String::from_utf8_lossy(&o.stdout).into_owned(),
        err: String::from_utf8_lossy(&o.stderr).into_owned(),
    };
    Ok(super::comparable(&outcome, dir))
}

/// Runs `git args` in `dir`, by one author at one time, so that equal trees have equal commits.
fn git(dir: &Path, args: &[&str]) -> Result<(), String> {
    const WHEN: &str = "2026-12-22T00:00:00Z";
    let o = Command::new("git")
        .args(["-c", "user.name=a", "-c", "user.email=a@b"])
        .args(args)
        .current_dir(dir)
        .env("GIT_AUTHOR_DATE", WHEN)
        .env("GIT_COMMITTER_DATE", WHEN)
        .output()
        .map_err(|e| format!("git: {e}"))?;
    if o.status.success() {
        Ok(())
    } else {
        Err(format!(
            "git {args:?}: {}",
            String::from_utf8_lossy(&o.stderr)
        ))
    }
}

/// Whose the target of a way is, and what else is edited before each build.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Place {
    /// The built package's, which has nothing else.
    Own,
    /// A dependency's, a module of the built package being edited.
    EditedPackage,
    /// A dependency's, a module of which is edited.
    EditedDependency,
}
use Place::{EditedDependency, EditedPackage, Own};

/// One side of a way: what each of its builds printed, and which of slean's gave its plan's answer.
struct Side {
    builds: Vec<(i32, Vec<String>)>,
    taken: Vec<bool>,
}

/// Lake's variables for one side's builds in `dir`, and the file slean says in what it does with a plan.
fn variables(dir: &Path) -> (String, std::path::PathBuf) {
    let cache = dir.join("cache").to_string_lossy().into_owned();
    (cache, dir.join("plan.log"))
}

/// The builds of the way `reads` in the fresh directory `dir`: three with nothing changed, one after a
/// file was read and two written that few ways look at, two after files, a directory and a commit appeared,
/// two after others went or moved, one with other variables and a line of standard input. Each but the first
/// two finds the plan of the one before.
fn builds(
    lake: &Path,
    dir: &Path,
    reads: &str,
    place: Place,
    sysroot: Option<(&str, &str)>,
    all: bool,
) -> Result<Side, String> {
    let _ = std::fs::remove_dir_all(dir);
    let w = dir.join("w");
    let io = |e: std::io::Error| format!("{}: {e}", w.display());
    let write = |f: &str, t: &str| super::write(&w.join(f), t);
    write("lean-toolchain", crate::util::TOOLCHAIN_FILE)?;
    if place == Own {
        write("lakefile.lean", &lakefile(reads))?;
    } else {
        write(
            "lakefile.lean",
            "import Lake\nopen Lake DSL\npackage w\nrequire p from \"dep\"\nlean_lib W\n",
        )?;
        write(
            "dep/lakefile.lean",
            &format!("{}lean_lib P\n", lakefile(reads)),
        )?;
    }
    write("file.txt", "one\n")?;
    write("quiet.txt", "nobody reads it\n")?;
    write("dir/a", "x")?;
    write("other/f", "x")?;
    // (a workspace of its own, whose module the one way that asks for it finds built later)
    write("other/lean-toolchain", crate::util::TOOLCHAIN_FILE)?;
    write(
        "other/lakefile.toml",
        "name = \"other\"\n[[lean_lib]]\nname = \"Q\"\nglobs = [\"Q.+\"]\n",
    )?;
    write("other/Q/B.lean", "def b := 1\n")?;
    // (The program `other/git` prints the files its arguments name.)
    write("other/rev-parse", "")?;
    write("other/HEAD", "a head\n")?;
    std::os::unix::fs::symlink("/bin/cat", w.join("other/git")).map_err(io)?;
    std::os::unix::fs::symlink("file.txt", w.join("link")).map_err(io)?;
    std::os::unix::fs::symlink("/proc/uptime", w.join("uptime")).map_err(io)?;
    let (cache, log) = variables(dir);
    let note = Path::new(&cache).join("slean").join("note.txt");
    super::write(&note, "a note\n")?;
    for d in [&w, &w.join("other")] {
        git(d, &["init", "-q", "-b", "main"])?;
    }
    git(&w, &["add", "file.txt"])?;
    git(&w, &["commit", "-qm", "one"])?;
    git(&w.join("other"), &["add", "f"])?;
    git(&w.join("other"), &["commit", "-qm", "one"])?;
    let log_to = format!("lake-plan={}", log.display());
    let mut side = Side {
        builds: Vec::new(),
        taken: Vec::new(),
    };
    // A plan trusts no stamp younger than the time a file system takes to tell two changes apart.
    let settle = || std::thread::sleep(Duration::from_millis(2_100));
    let mut n = 0;
    let mut run = |more: &[(&str, &str)], input: &str| -> Result<(), String> {
        n += 1;
        let (w_n, p_n) = match place {
            Own => (None, None),
            EditedPackage => (Some(n), Some(1)),
            EditedDependency => (Some(1), Some(n)),
        };
        if let (Some(w_n), Some(p_n)) = (w_n, p_n) {
            if n == 1 || place == EditedPackage {
                // (it asks for what the edit changes: slean leaves it as it was else, spec 043 FR34)
                write("W.lean", &format!("import P\ndef w := {w_n} + p\n"))?;
            }
            if n == 1 || place == EditedDependency {
                write("dep/P.lean", &format!("def p := {p_n}\n"))?;
            }
            settle();
        }
        let mut env: Vec<(&str, &str)> = vec![
            ("XDG_CACHE_HOME", &cache),
            ("SLEAN_LOG", &log_to),
            ("ADV_ONE", "1"),
        ];
        env.extend(sysroot);
        env.extend(more);
        let _ = std::fs::remove_file(&log);
        let args: &[&str] = match place {
            Own => &["build"],
            _ => &["build", "W", "p/t"],
        };
        let (code, mut lines) = build(lake, &w, args, &env, input)?;
        if place != Own {
            lines = lines
                .iter()
                .map(|l| super::after_an_edit::without_total(l))
                .collect();
            lines.sort();
        }
        side.builds.push((code, lines));
        let said = std::fs::read_to_string(&log).unwrap_or_default();
        side.taken.push(said.contains("lake plan: taken"));
        Ok(())
    };
    settle();
    run(&[], "")?;
    // (What the first build made is as young as that for the second, which makes the plan.)
    settle();
    for _ in 0..2 {
        run(&[], "")?;
    }
    // Three changes only the ways that ask see: when a file was last read, and what two hold.
    std::fs::read(w.join("quiet.txt")).map_err(io)?;
    super::write(&note, "another note\n")?;
    write("other/HEAD", "another head\n")?;
    run(&[], "")?;
    if !all {
        return Ok(side);
    }
    write("file.txt", "another\n")?;
    git(&w, &["commit", "-qam", "two"])?;
    write("dir/b/c", "x")?;
    write("flag", "")?;
    write("later/there", "")?;
    if reads.contains("Q/B.olean") {
        let env: Vec<(&str, &str)> = sysroot.into_iter().collect();
        let (code, said) = build(lake, &w.join("other"), &["build", "Q"], &env, "")?;
        if code != 0 {
            return Err(format!("{}: {said:?}", w.join("other").display()));
        }
    }
    settle();
    for _ in 0..2 {
        run(&[], "")?;
    }
    std::fs::remove_file(w.join("dir/a")).map_err(io)?;
    write("new.txt", "n")?;
    std::fs::remove_file(w.join("link")).map_err(io)?;
    std::os::unix::fs::symlink("dir/b/c", w.join("link")).map_err(io)?;
    write("other/f", "y")?;
    git(&w.join("other"), &["commit", "-qam", "two"])?;
    settle();
    for _ in 0..2 {
        run(&[], "")?;
    }
    // (the last one: the plan that it leaves is for these variables, and would hide what changes behind it)
    run(
        &[
            ("ADV_ONE", "2"),
            ("TZ", "Asia/Tokyo"),
            ("TMP", "/nowhere"),
            ("TEMP", "/nowhere"),
        ],
        "typed\n",
    )?;
    Ok(side)
}

/// What is wrong with one way.
fn way(
    dir: &Path,
    lake: &Path,
    stock: &Path,
    sysroot: (&str, &str),
    (name, must, reads): (&str, Must, &str),
    place: Place,
) -> Result<Vec<String>, String> {
    let name = match place {
        Own => name.to_string(),
        _ => format!("{name}, in a dependency ({place:?})"),
    };
    let mut wrong = Vec::new();
    let own = builds(
        lake,
        &dir.join("slean"),
        reads,
        place,
        Some(sysroot),
        must != Run,
    )?;
    if must == Run {
        for (i, taken) in own.taken.iter().enumerate() {
            if *taken {
                wrong.push(format!(
                    "{name}: build {} gave an earlier one's answer: {:?}",
                    i + 1,
                    own.builds[i].1
                ));
            }
        }
        if own.builds.iter().any(|b| b.0 != 0) {
            wrong.push(format!("{name}: {:?}", own.builds));
        }
        return Ok(wrong);
    }
    let right = builds(stock, &dir.join("stock"), reads, place, None, true)?;
    // The way itself: stock Lake's target reads, and sees what changes.
    let read = |b: &(i32, Vec<String>)| {
        b.0 == 0
            && b.1
                .iter()
                .any(|l| l.contains("read: ") && !l.contains("read: an error"))
    };
    let said: std::collections::BTreeSet<Vec<&String>> = right
        .builds
        .iter()
        .map(|b| b.1.iter().filter(|l| l.contains("read: ")).collect())
        .collect();
    let still = matches!(must, KeepStill | MatchStill);
    if !read(&right.builds[0]) || still != (said.len() == 1) {
        wrong.push(format!("{name}: stock Lake's builds say {said:?}"));
    }
    for (i, (a, b)) in own.builds.iter().zip(&right.builds).enumerate() {
        if a != b {
            wrong.push(format!(
                "{name}: build {}: slean (its plan taken: {}) {a:?}, stock Lake {b:?}",
                i + 1,
                own.taken[i]
            ));
        }
    }
    if place == Own && matches!(must, Keep | KeepStill) && !own.taken[2] {
        wrong.push(format!(
            "{name}: the third build, nothing changed, ran again: a plan holds this read"
        ));
    }
    Ok(wrong)
}

/// The ways after which slean's `lake build` says what stock Lake's doesn't, or gives an answer of an
/// earlier run it can't know to be right.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let stock = super::reference_lake()?;
    let ways: Vec<_> = [Own, EditedPackage, EditedDependency]
        .into_iter()
        .flat_map(|place| READS.iter().map(move |w| (*w, place)))
        .collect();
    let next = std::sync::atomic::AtomicUsize::new(0);
    let wrong = std::sync::Mutex::new(Vec::new());
    // (measured: 88 at once hold 60 GiB)
    let most = slean_oracle::machine::cpus().div_ceil(2).min(ways.len());
    let room = slean_oracle::room::take(750 * slean_oracle::room::MIB, most);
    slean_base::sync::scope(|s| {
        for _ in 0..room.at_once {
            s.spawn(|| {
                loop {
                    let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    let Some(&(w, place)) = ways.get(i) else {
                        break;
                    };
                    let dir = scratch
                        .join(format!("{place:?}"))
                        .join(w.0.replace([' ', ',', '\''], "-"));
                    let found = way(&dir, lake, &stock, sysroot, w, place)
                        .unwrap_or_else(|e| vec![format!("{}: {e}", w.0)]);
                    wrong
                        .lock()
                        .unwrap_or_else(|e| e.into_inner())
                        .extend(found);
                }
            });
        }
    });
    let mut wrong = wrong.into_inner().unwrap_or_else(|e| e.into_inner());
    wrong.sort();
    Ok(wrong)
}
