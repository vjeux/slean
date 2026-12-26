//! Step 150 (spec 031 FR139): what a build puts back from Lake's artifact cache is there at every moment, whole and with its trace, for whoever
//! else reads the workspace. An editor starts a `lake setup-file` for each open file, all at once; each of them looks at every module below,
//! and where the cache is on, each of them restored every module again. (Until Dec 25, 2026 a module had no trace for a moment each time: another
//! one that looked then took it for not built, removed it, and a third found no file. 4 of 120 starts failed so by stock Lake, 42 by slean's.)
//!
//! Two of its modules have an `.ilean` whose hash begins with a number as JSON writes one, 72 with 70,866,570,522 zeros behind it. (Until Dec 26, 2026
//! every command after the first build read the hash as JSON. On Lean 4.33 to 4.35 the parser works such a number out, and it ended the process.)

use super::{Outcome, run_in, write};
use slean_base::file::FileId;
use slean_base::part::Part;
use slean_pack::lake_traces;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

/// The modules of the library: each imports the four before it.
const MODULES: usize = 24;
/// Modules of one definition, named by its number, and how the hash of each one's `.ilean` begins: that file's format is another one from Lean 4.37 on.
const NUMBERS: [(usize, &str); 4] = [
    (547, "72e70866570522"),
    (1695, "6e162495426"),
    (918, "1977e4581059778"),
    (1289, "7e81017540935"),
];
/// How many commands run at once, and how often.
const AT_ONCE: usize = 12;
const ROUNDS: usize = 6;

/// The workspace `ws` with Lake's artifact cache on: `MODULES` modules, and one with a long name. The setting `own` puts its library's files
/// into another directory, where no pack holds Lake's records.
fn workspace(ws: &Path, own: &str) -> Result<(), String> {
    write(&ws.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
    write(
        &ws.join("lakefile.toml"),
        &format!(
            "name = \"r\"\ndefaultTargets = [\"R\"]\nenableArtifactCache = true\nrestoreAllArtifacts = true\n{own}\n\
             [[lean_lib]]\nname = \"R\"\nglobs = [\"R.+\", \"L.+\"]\n"
        ),
    )?;
    for m in 0..MODULES {
        let mut text = String::new();
        for below in m.saturating_sub(4)..m {
            text += &format!("import R.M{below}\n");
        }
        text += &format!("def m{m} : Nat := {m}\ntheorem t{m} : m{m} = {m} := rfl\n");
        write(&ws.join(format!("R/M{m}.lean")), &text)?;
    }
    for (n, _) in NUMBERS {
        let text = format!("def d{n} : Nat := {n}\n");
        write(&ws.join(format!("L/M{n}.lean")), &text)?;
    }
    // (a name as long as stock Lake builds it, whose hash's file no disk takes from v4.36.0 on: step 119)
    let long = "A".repeat(super::LONGEST_NAME);
    write(
        &ws.join(format!("R/{long}.lean")),
        "import R.M0\ndef long : Nat := m0\n",
    )
}

/// A file, which one it is on the disk, and when it was written.
type Found = (PathBuf, Option<FileId>);

/// Every file of the library's directory `lib`.
fn files(lib: &Path) -> Vec<Found> {
    let mut found = Vec::new();
    let mut dirs = vec![lib.to_path_buf()];
    while let Some(dir) = dirs.pop() {
        for file in std::fs::read_dir(&dir).into_iter().flatten().flatten() {
            let path = file.path();
            match path.is_dir() {
                true => dirs.push(path),
                false => {
                    let which = FileId::at(&path, false);
                    found.push((path, which));
                }
            }
        }
    }
    found.sort_by(|a, b| a.0.cmp(&b.0));
    found
}

fn said(what: &str, o: &Outcome) -> String {
    format!("{what}: exit {}\n{}{}", o.code, o.out, o.err)
}

/// What is wrong with the commands of `lake`, whose toolchain is at `sysroot`.
pub(super) fn wrong(scratch: &Path, lake: &Path, sysroot: &str) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    let mut wrong = Vec::new();
    for (name, own) in [
        ("packs", ""),
        ("own-directory", "leanLibDir = \"library\"\n"),
    ] {
        let ws = scratch.join(name);
        workspace(&ws, own)?;
        let cache = scratch.join(format!("{name}-cache")).display().to_string();
        let env = [
            ("LAKE_CACHE_DIR", cache.as_str()),
            ("LEAN_SYSROOT", sysroot),
        ];
        let lib = match own.is_empty() {
            true => ws.join(".lake/build/lib/lean"),
            false => ws.join(".lake/build/library"),
        };
        let mut build = |what: &str| -> Result<(), String> {
            let o = run_in(&ws, lake, &["build"], &env)?;
            if o.code != 0 {
                wrong.push(said(&format!("{name}: {what}"), &o));
            }
            Ok(())
        };
        build("the first build")?;
        let numbers = NUMBERS.iter().filter(|(n, begins)| {
            let hash = lib.join(format!("L/M{n}.ilean.hash"));
            let record = lake_traces::get_now(&hash).map(|r| r.data);
            let says = record.or_else(|| std::fs::read(&hash).ok());
            says.is_some_and(|says| says.starts_with(begins.as_bytes()))
        });
        let numbers = numbers.count();
        if numbers < 2 {
            return Err(format!(
                "{name}: {numbers} modules with an `.ilean` whose hash begins with a number: this version writes it otherwise, and others have to be found"
            ));
        }
        // Everything is there: nobody writes any of it again.
        let before = files(&lib);
        build("a build with nothing to do")?;
        build("another build with nothing to do")?;
        if files(&lib) != before {
            wrong.push(format!(
                "{name}: a build with nothing to do wrote what was there"
            ));
        }
        let mut failed = Vec::new();
        for round in 0..ROUNDS {
            let one = |m: usize| {
                Command::new(lake)
                    .args(["setup-file", &format!("R/M{m}.lean")])
                    .current_dir(&ws)
                    .env("SLEAN_CDN", "0")
                    .env("LAKE_CACHE_DIR", &cache)
                    .env("LEAN_SYSROOT", sysroot)
                    .stdin(Stdio::null())
                    .stdout(Stdio::piped())
                    .stderr(Stdio::piped())
                    .spawn()
                    .map_err(|e| e.to_string())
            };
            let running: Result<Vec<_>, _> = (MODULES - AT_ONCE..MODULES).map(one).collect();
            for command in running? {
                let o = command.wait_with_output().map_err(|e| e.to_string())?;
                if !o.status.success() {
                    let text = String::from_utf8_lossy(&o.stderr).into_owned();
                    failed.push(format!("round {round}: {}\n{text}", o.status));
                }
            }
        }
        if !failed.is_empty() {
            let (n, all) = (failed.len(), ROUNDS * AT_ONCE);
            let first = failed.swap_remove(0);
            wrong.push(format!(
                "{name}: {n} of {all} `lake setup-file` failed, {AT_ONCE} at once; {first}"
            ));
        }
        if files(&lib) != before {
            wrong.push(format!("{name}: `lake setup-file` wrote what was there"));
        }
        // Another module's file under a right trace is no module of it: spec 031 FR139 asks its bytes.
        let (of, other) = (lib.join("R/M3.slean"), lib.join("R/M5.slean"));
        let trace = Part::Trace.beside(&of);
        let says = lake_traces::get_now(&trace).map(|r| r.data);
        std::fs::copy(&other, &of).map_err(|e| format!("{}: {e}", of.display()))?;
        if let Some(says) = says {
            lake_traces::written_elsewhere(&trace);
            if !lake_traces::put(&trace, &says) {
                return Err(format!("{}: no place for a trace", of.display()));
            }
        }
        let use_it = "import R.M3\nexample : m3 = 3 := t3\n";
        write(&ws.join("Use.lean"), use_it)?;
        let o = run_in(&ws, lake, &["build"], &env)?;
        let used = run_in(&ws, lake, &["env", "lean", "Use.lean"], &env)?;
        if o.code != 0 || used.code != 0 {
            wrong.push(said(
                &format!("{name}: a module's file with another one's text"),
                &o,
            ));
            wrong.push(said(&format!("{name}: and what imports it"), &used));
        }
        // Without its directory everything comes back, and none is built.
        std::fs::remove_dir_all(&lib).map_err(|e| e.to_string())?;
        let o = run_in(&ws, lake, &["build"], &env)?;
        if o.code != 0 || format!("{}{}", o.out, o.err).contains("Built") {
            wrong.push(said(&format!("{name}: a build out of the cache"), &o));
        }
        let names = |all: &[Found]| {
            all.iter()
                .map(|(path, ..)| path.clone())
                .collect::<Vec<_>>()
        };
        let after = files(&lib);
        if names(&after) != names(&before) {
            wrong.push(format!("{name}: out of the cache: {:?}", names(&after)));
        }
    }
    Ok(wrong)
}
