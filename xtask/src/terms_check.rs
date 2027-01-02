//! `cargo xtask terms-check`: when slean makes the types and values of Lean's library's constants, by itself, on each kind of disk (spec 017
//! FR83, spec 004 FR92).
//!
//! They're made when somebody reads them, whatever the disk; in a program that a user compiled, too, unless its C code may have a handler for signals. (Until Dec 29, 2026 the disk decided: ext4, XFS and
//! btrfs tell of every change to a file, a container's overlay and a tmpfs don't. Dec 26: 1.23.0 was public when somebody noticed that every check of it had run in
//! containers, so in the way that most users don't have.) That's asked here on both kinds of disk, since no other check would notice it if slean took the other way.

use crate::util::{Args, repo_root};
use slean_olean::file::Told;
use slean_oracle::process::{Exit, Spec};
use slean_oracle::toolchain::clean_env;
use slean_pack::install::CORE;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

pub const USAGE: &str = "  terms-check [--toolchain DIR] [--on DIR]
      spec 004 FR92: a slean toolchain (default target/slean-toolchain) is put on a disk that tells of every change to a file (ext4, XFS or
      btrfs: DIR, or the first that is one of this checkout's target/, the temporary directory and the home) and in a tmpfs, by `unshare`.
      `lean`, a `lake build`, the `repl` and two of a user's own programs say there when they make the types and values of the library's
      constants: as they're read on both, and at the import in the program whose C code asks for signals' handlers. What they say of a file with
      proofs, a macro and an error is the same each time. An error, too, where this machine has no such disk: then nobody has asked it.
";

/// How slean's log names the two ways (`SLEAN_LOG=env-loader`).
const LATE: &str = "made when they're read";
const NOW: &str = "made at the import: ";

/// How long after a file was written its disk's clock has moved on: before that, another change to it could have the same time.
pub(crate) const MOMENT: Duration = Duration::from_millis(50);

/// A workspace whose modules import all of Lean: with proofs, a macro of its own, an error, and two programs that import a part of Lean themselves, one with C code that could have a handler for signals.
const FILES: [(&str, &str); 7] = [
    (
        "lakefile.toml",
        "name = \"terms\"\ndefaultTargets = [\"Terms\", \"program\", \"handles\"]\n\n[[lean_lib]]\nname = \"Terms\"\n\n\
         [[lean_exe]]\nname = \"program\"\nroot = \"Program\"\nsupportInterpreter = true\n\n\
         [[lean_exe]]\nname = \"handles\"\nroot = \"Handles\"\nsupportInterpreter = true\nmoreLinkArgs = [\"own.c\"]\n",
    ),
    ("lean-toolchain", crate::util::TOOLCHAIN_FILE),
    (
        "Terms.lean",
        "import Lean\nopen Lean Elab Tactic\n\
         syntax \"by_the_library\" : tactic\n\
         macro_rules | `(tactic| by_the_library) => `(tactic| first | omega | simp_all)\n\
         theorem sum (a b : Nat) (h : a < b) : a + 1 ≤ b := by by_the_library\n\
         theorem lists (xs : List Nat) : (xs ++ []).length = xs.length := by by_the_library\n\
         #print axioms sum\n#print axioms lists\n\
         #eval show MetaM Unit from do logInfo m!\"{(← getConstInfo ``Nat.lt_irrefl).type}\"\n",
    ),
    (
        "Wrong.lean",
        "import Terms\ntheorem wrong (a b : Nat) : a + b = a := by by_the_library\n#check (sum : Nat)\n",
    ),
    ("Program.lean", IMPORTS),
    ("Handles.lean", IMPORTS),
    (
        "own.c",
        "extern void (*signal(int, void (*)(int)))(int);\nvoid may_handle(void) { signal(2, 0); }\n",
    ),
];

/// What both programs are.
const IMPORTS: &str = "import Lean\nopen Lean\ndef main : IO Unit := do\n  initSearchPath (← findSysroot)\n  \
    let env ← importModules #[{module := `Init}] {}\n  \
    IO.println s!\"{(env.find? ``Nat.add_comm).map (·.levelParams.length)}\"\n";

pub fn run_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = Args::parse(args, &["toolchain", "on", "in-memory"])?;
    args.check(&["toolchain", "on", "in-memory"])?;
    let toolchain = args.value("toolchain").map(PathBuf::from);
    let toolchain = toolchain.unwrap_or_else(|| repo_root().join("target/slean-toolchain"));
    let toolchain = std::fs::canonicalize(&toolchain).map_err(|e| at(&toolchain, e))?;
    // (the other half of this check, started below in a place of its own)
    if let Some(dir) = args.value("in-memory").map(Path::new) {
        crate::release::mount_memory(dir, "8g")?;
        let said = asked(&toolchain, dir, false)?;
        let file = dir.with_extension("said");
        return std::fs::write(&file, said).map_err(|e| at(&file, e));
    }
    let given = args.value("on").map(PathBuf::from);
    let place = disk_that_tells(given).ok_or(
        "terms-check: no directory here lies on a disk that tells of every change to a file (ext4, XFS, btrfs), which most users have: \
         give one by `--on DIR`, or run it on another machine",
    )?;
    let dir = own_directory(&place, "terms-check");
    let ended = both(&toolchain, &dir);
    let _ = std::fs::remove_dir_all(&dir);
    ended
}

/// The two halves in the new directory `dir`: on its disk, and in a tmpfs in it.
fn both(toolchain: &Path, dir: &Path) -> Result<(), String> {
    let (disk, memory) = (dir.join("disk"), dir.join("memory"));
    for d in [&disk, &memory] {
        std::fs::create_dir_all(d).map_err(|e| at(d, e))?;
    }
    let on_disk = asked(toolchain, &disk, true)?;
    let mut inside = Command::new("unshare");
    inside.args(["--user", "--map-root-user", "--mount", "--"]);
    inside.arg(std::env::current_exe().map_err(|e| e.to_string())?);
    inside.args(["terms-check", "--toolchain"]).arg(toolchain);
    inside.arg("--in-memory").arg(&memory);
    let ended = inside.output().map_err(|e| format!("{inside:?}: {e}"))?;
    let of = |bytes: &[u8]| String::from_utf8_lossy(bytes).into_owned();
    print!("{}", of(&ended.stdout));
    if !ended.status.success() {
        return Err(format!("in a tmpfs: {}", of(&ended.stderr).trim()));
    }
    let file = memory.with_extension("said");
    let in_memory = std::fs::read_to_string(&file).map_err(|e| at(&file, e))?;
    if on_disk != in_memory {
        return Err(format!(
            "terms-check: the two say something else\n--- on the disk ---\n{on_disk}\n--- in a tmpfs ---\n{in_memory}"
        ));
    }
    println!(
        "terms-check: ok: made when they're read on the disk and in a tmpfs, and the same said on both"
    );
    Ok(())
}

fn at(path: &Path, e: std::io::Error) -> String {
    format!("{}: {e}", path.display())
}

/// The directory `given`, else the first of this checkout's `target/`, the temporary directory and the home, that lies on a disk that tells
/// of every change to a file, as most users' files do.
pub(crate) fn disk_that_tells(given: Option<PathBuf>) -> Option<PathBuf> {
    let home = std::env::var_os("HOME").map(PathBuf::from);
    let here = [
        Some(repo_root().join("target")),
        Some(std::env::temp_dir()),
        home,
    ];
    let places = match given {
        Some(dir) => vec![dir],
        None => here.into_iter().flatten().collect(),
    };
    let mut places = places.into_iter();
    places.find(|dir| tells(dir).unwrap_or(false))
}

/// A new directory's name in `place` for what a run of the check `check` puts there. What an earlier run left there goes, if its process is gone and
/// it's older than an hour, more than any run takes: one that was killed can't take its gigabytes with it.
pub(crate) fn own_directory(place: &Path, check: &str) -> PathBuf {
    let of = format!("slean-{check}-");
    for left in std::fs::read_dir(place).into_iter().flatten().flatten() {
        let name = left.file_name().to_string_lossy().into_owned();
        let whose = name.strip_prefix(&of).and_then(|p| p.parse::<u32>().ok());
        let age = left.metadata().and_then(|m| m.modified()).ok();
        let old = age.and_then(|made| made.elapsed().ok()) > Some(Duration::from_secs(3600));
        if old && whose.is_some_and(|pid| slean_base::mem::held_by(pid).is_none()) {
            let _ = std::fs::remove_dir_all(left.path());
        }
    }
    place.join(format!("{of}{}", std::process::id()))
}

/// Puts a copy of the toolchain at `from` into the new directory `to`, as it is once somebody has had it for a moment: a release's library is
/// unpacked where it's first read, and of a file that was written just now nobody can say that it's done.
pub(crate) fn install(from: &Path, to: &Path) -> Result<(), String> {
    crate::util::copy_tree(from, to)?;
    // (with `--verbose` it reads the library, to say how)
    let first = clean_env(Spec::new(to.join("bin/lean"), to));
    let first = first.args(["--slean-version", "--verbose"]);
    let log = to.with_extension("first.log");
    slean_oracle::process::run_checked(&first, &log, "the copy's first run")?;
    std::thread::sleep(MOMENT);
    Ok(())
}

/// Whether the disk of `dir` tells of every change to a file of its: what slean asks of its library's.
pub(crate) fn tells(dir: &Path) -> std::io::Result<bool> {
    let file = dir.join(format!(".slean-terms-check-{}", std::process::id()));
    std::fs::write(&file, "a")?;
    std::thread::sleep(MOMENT);
    let opened = slean_olean::file::open(&file);
    let _ = std::fs::remove_file(&file);
    Ok(opened?.told() == Told::All)
}

fn place(on_disk: bool) -> &'static str {
    match on_disk {
        true => "on the disk",
        false => "in a tmpfs",
    }
}

/// What the toolchain says in `dir`, where a copy of it is put, having made the terms as it should: as they're read, wherever it lies.
fn asked(toolchain: &Path, dir: &Path, on_disk: bool) -> Result<String, String> {
    let (tc, ws) = (dir.join("toolchain"), dir.join("workspace"));
    crate::util::copy_tree(toolchain, &tc)?;
    std::fs::create_dir_all(&ws).map_err(|e| at(&ws, e))?;
    // (a release's library is unpacked where it's first read. One that was written a moment ago may still be written to.)
    let version = ["--slean-version", "--verbose"];
    run(&tc, &ws, "lean", &version, &dir.join("log-first"))?;
    std::thread::sleep(MOMENT);
    // What whoever wonders is told to look at.
    let (_, says) = run(&tc, &ws, "lean", &version, &dir.join("log-version"))?;
    if !says.contains(&format!("types and values in imported modules: {LATE}")) {
        return Err(format!(
            "terms-check: `lean --slean-version --verbose` {}: {says}",
            place(on_disk)
        ));
    }
    for (name, text) in FILES {
        let file = ws.join(name);
        std::fs::write(&file, text).map_err(|e| at(&file, e))?;
    }
    let mut said = String::new();
    // (each with its exit code; the programs were linked by the build)
    let steps: [(&str, &[&str], i32, bool); 6] = [
        ("lean", &["Terms.lean"], 0, true),
        ("lake", &["build"], 0, true),
        ("lake", &["env", "lean", "Wrong.lean"], 1, true),
        ("lake", &["env", "repl"], 0, true),
        ("lake", &["env", ".lake/build/bin/program"], 0, true),
        ("lake", &["env", ".lake/build/bin/handles"], 0, false),
    ];
    for (i, (program, args, exit, late)) in steps.into_iter().enumerate() {
        let what = format!("`{program} {}` {}", args.join(" "), place(on_disk));
        let log = dir.join(format!("log-{i}"));
        let (code, out) = run(&tc, &ws, program, args, &log)?;
        if code != Exit::Code(exit) {
            return Err(format!("terms-check: {what}: {code}\n{out}"));
        }
        let made = std::fs::read_to_string(&log).map_err(|e| at(&log, e))?;
        ways(&made, late).map_err(|why| format!("terms-check: {what}: {why}"))?;
        println!(
            "terms-check: {what}: {}",
            if late { LATE } else { "made at the import" }
        );
        // (how long a build took, and in which order it said things, is no answer)
        let answer = |l: &&str| !l.contains("Built") && !l.contains("Build completed");
        out.lines()
            .filter(answer)
            .for_each(|l| said.push_str(&format!("{program} {}: {l}\n", args.join(" "))));
    }
    Ok(said)
}

/// An error unless the log `made` of a program says that the terms were made, and each time as they should be: `late`, or at the import.
fn ways(made: &str, late: bool) -> Result<(), String> {
    let of = |l: &str| {
        let (_, how) = l.split_once(&format!("{CORE}: "))?;
        l.contains("types and values of ").then(|| how.to_string())
    };
    let all: Vec<String> = made.lines().filter_map(of).collect();
    let is_right = |how: &String| match late {
        true => how == LATE,
        false => how.starts_with(NOW),
    };
    match all.iter().find(|how| !is_right(how)) {
        Some(how) => Err(format!(
            "the library's terms are {how}, and should be made {}",
            if late {
                "when they're read"
            } else {
                "at the import"
            }
        )),
        None if all.is_empty() => Err("it read nothing of the library".into()),
        None => Ok(()),
    }
}

/// `program` of the toolchain `tc` in `ws`, with a home of its own: how it ended, and what it said. Where it makes terms is in `log`.
fn run(
    tc: &Path,
    ws: &Path,
    program: &str,
    args: &[&str],
    log: &Path,
) -> Result<(Exit, String), String> {
    let bin = tc.join("bin");
    let home = ws.with_file_name("home");
    std::fs::create_dir_all(&home).map_err(|e| at(&home, e))?;
    let mut spec = clean_env(Spec::new(bin.join(program), ws))
        .args(args)
        .env("PATH", format!("{}:/usr/bin:/bin", bin.display()))
        .env("HOME", &home)
        .env("XDG_CACHE_HOME", home.join("cache"))
        .env("SLEAN_CDN", "0")
        .env("SLEAN_LOG", format!("env-loader={}", log.display()))
        .timeout(Duration::from_secs(300));
    if args == ["env", "repl"] {
        let input = ws.join("repl.in");
        let text = "{\"cmd\": \"import Lean\\ntheorem one (a : Nat) : a * 1 = a := by simp\\n#print axioms one\"}\n\n";
        std::fs::write(&input, text).map_err(|e| at(&input, e))?;
        spec.stdin = Some(input);
    }
    let out = log.with_extension("out");
    let ran = slean_oracle::process::run(&spec, &out)?;
    let said = std::fs::read_to_string(&out).map_err(|e| at(&out, e))?;
    Ok((ran.exit, said))
}

#[cfg(test)]
mod tests {
    use super::{own_directory, ways};

    /// spec 004 FR92: what a killed run left goes with the next one, and nothing that somebody may still use.
    #[cfg(unix)]
    #[test]
    fn a_killed_run_s_directory_goes_with_the_next_run() {
        let place = std::env::temp_dir().join(format!("own-directory-{}", std::process::id()));
        // (no system gives a process so high a number)
        let left = |name: &str, hours: u64| {
            let dir = place.join(name);
            std::fs::create_dir_all(dir.join("mathlib4")).unwrap();
            let then = std::time::SystemTime::now() - std::time::Duration::from_secs(hours * 3600);
            let opened = std::fs::File::open(&dir).unwrap();
            opened.set_modified(then).unwrap();
            dir
        };
        let own = std::process::id();
        let gone = left("slean-a-4000000000", 2);
        let stays = [
            left("slean-a-4000000001", 0),
            left(&format!("slean-a-{own}"), 2),
            left("slean-b-4000000000", 2),
            left("slean-a-of-mine", 2),
        ];
        assert_eq!(own_directory(&place, "a"), stays[1]);
        assert!(!gone.exists());
        assert!(stays.iter().all(|d| d.join("mathlib4").is_dir()));
        std::fs::remove_dir_all(&place).unwrap();
    }

    /// spec 004 FR92: what a program's log has to say of the library's terms.
    #[test]
    fn a_log_says_which_way_was_taken() {
        let line = |how: &str| format!("types and values of /t/lib/lean/core.slean: {how}\n");
        let late = line("made when they're read");
        let now = line("made at the import: nobody may answer for a read of what isn't there yet");
        assert_eq!(
            ways(&format!("cold 2419 [A]\n{late}read: 1\n"), true),
            Ok(())
        );
        assert_eq!(ways(&now, false), Ok(()));
        assert!(
            ways(&now, true)
                .unwrap_err()
                .contains("at the import: nobody")
        );
        assert!(ways(&late, false).is_err());
        // (one process of several that goes the other way, and a program that never came to it)
        assert!(ways(&format!("{late}{now}"), true).is_err());
        assert!(ways("cold 2419 [A]\n", true).is_err());
        let another =
            "types and values of /p/Mathlib.package.slean: made when they're read\n".to_string();
        assert!(ways(&another, true).is_err());
    }
}
