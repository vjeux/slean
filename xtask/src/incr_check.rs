//! `cargo xtask incr-check`: spec 043's cut-off against a run without a snapshot. Each scenario
//! file (tests/incr-edits) holds the versions of one file, between `-- incr-edits: next version`
//! lines, each marked `(spliced)` when the cut-off must give back the commands after its edit
//! and `(declined)` when it must not. The first version is elaborated with `--incr-save`; each
//! next one with `--incr-load` of the last version's snapshot, then without, and every output
//! (`.olean` parts, `.ilean`, the messages) must be the same; then its own snapshot is saved for
//! the next, as Lake's background save does (spec 043 DEC-6). Beside that each version goes on from what the one before it saved as
//! it went on from the one before that (spec 014 FR98), with the same messages. Then every scenario's second version
//! is elaborated with `--incr-load` again, all of them at once as sessions of one
//! `lean --lake-worker` (spec 044), as Lake builds modules, each against its run without a
//! snapshot. A file of `-- reads:` lines (tests/incr-reads) holds what its commands' recordings
//! must hold, and must not, instead: what the cut-off decides by.
use crate::util::{Args, par_map, repo_root};
use slean_oracle::toolchain::users_command;
use std::collections::HashMap;
use std::io::{BufRead, BufReader, Read};
use std::path::{Path, PathBuf};

pub const USAGE: &str = "  incr-check [--slean BIN] [--keep] [--lake] [--edits] <file or dir>...
      spec 043's cut-off against a run without a snapshot, over the scenario files given (each
      `.lean` file of a directory; default tests/incr-edits, tests/incr-reads): their versions,
      between
      `-- incr-edits: next version` lines, each marked `(spliced)` or `(declined)`. Each version
      after the first is elaborated with `--incr-load` of the previous one's snapshot and
      without: every output (`.olean` parts, `.ilean`, messages) must be the same, and the
      cut-off must have spliced the later commands or declined as marked. Then each scenario's
      second version is loaded again, all of them at once as sessions of one `lean
      --lake-worker` (spec 044), each compared with its run without a snapshot. In a file with
      `-- reads: body of <name>` lines, the recording of the command after each must hold a read
      of that constant's proof or value (or of every constant whole); after `-- reads: no body
      of <name>`, it must hold none; after `-- reads: state of <extension>` it must hold a read of that extension's
      state, and after `no state of` none; after `-- reads: outside`, it must say that the command
      reached outside Lean, and after `-- reads: nothing outside` that it did not; after `-- reads: a place`
      that its code asked where something stands in the file (spec 043 FR30), and after `no place` that it
      did not; after `a byte` that it asked for more than a line of its own, and after `no byte` that it did not (FR35);
      after `a number` that the number of one of its fresh names showed, and after `no number` that none did; after `an
      auxiliary number` that one showed by which the file's own auxiliary declarations are counted, and after `no auxiliary
      number` that none did (FR38).
      Such a file is elaborated twice: by the interpreter alone, and with each function compiled at its first call.
      --keep leaves the scratch directory. BIN defaults to target/slean-toolchain/bin/lean.
      A `-- incr-edits: with <args>` line gives each run of its scenario these besides.
      Then snapshots over a module of the check's own (spec 043 FR25): copied whole they're read, and
      once the module's file is written again with the same bytes; with the region of one and the
      modules' list of another they're the region's; once the module's file holds something else, as
      an `.olean` and as a `.slean`, each load ends with an error. Loaded beside runs that save there all
      the time, they give the messages of a run without one. And over two modules of one package pack
      that each package has by a name of its own: its rows are gone through once, and a load ends with an
      error once either name is another pack's.
      --edits: tests/incr-edits (or the files given) alone, without these last three, which a landing asks.
      --lake: `lake build` after an edit instead (spec 043 FR17), over the workspace scenarios
      given (default tests/incr-lake): their files after `-- incr-lake: <path>` lines, their
      edits after `-- incr-lake: edit <path>` lines (the other files an edit writes after
      `-- incr-lake: also <path>` lines). Each edit is built with the toolchain's `lake` (BIN's
      sibling): every output must be byte for byte a clean build's in the same directory.
";

/// What a version's marker asks of the cut-off.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Expect {
    Spliced,
    Declined,
}

/// The versions of a scenario file: the first one's text, then each next one's with what its
/// marker asks.
pub fn versions(text: &str) -> Result<(String, Vec<(String, Expect)>), String> {
    let mut first = String::new();
    let mut rest: Vec<(String, Expect)> = Vec::new();
    for line in text.split_inclusive('\n') {
        if let Some(marker) = line.trim_end().strip_prefix("-- incr-edits: next version") {
            let expect = match marker.trim() {
                "(spliced)" => Expect::Spliced,
                "(declined)" => Expect::Declined,
                m => {
                    return Err(format!(
                        "a version marker is `(spliced)` or `(declined)`, not `{m}`"
                    ));
                }
            };
            rest.push((String::new(), expect));
        } else if let Some((t, _)) = rest.last_mut() {
            t.push_str(line);
        } else {
            first.push_str(line);
        }
    }
    if rest.is_empty() {
        return Err("no `-- incr-edits: next version` line".into());
    }
    Ok((first, rest))
}

/// What the runs of a scenario are given besides: the words of its `-- incr-edits: with …` lines.
fn given(text: &str) -> Vec<String> {
    let first = text.split("-- incr-edits: next version").next();
    let with = first.unwrap_or("").lines();
    let with = with.filter_map(|l| l.strip_prefix("-- incr-edits: with "));
    with.flat_map(str::split_whitespace)
        .map(str::to_owned)
        .collect()
}

pub fn run_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = Args::parse(args, &["slean"])?;
    args.check(&["slean", "keep", "lake", "edits"])?;
    let root = repo_root();
    let bin = args
        .value("slean")
        .map(PathBuf::from)
        .unwrap_or_else(|| root.join("target/slean-toolchain/bin/lean"));
    if args.has("lake") {
        let inputs: Vec<PathBuf> = if args.positional.is_empty() {
            vec![root.join("tests/incr-lake")]
        } else {
            args.positional.iter().map(PathBuf::from).collect()
        };
        return crate::incr_lake::run(&bin.with_file_name("lake"), &inputs, args.has("keep"));
    }
    let edits_alone = args.has("edits");
    let inputs: Vec<PathBuf> = if args.positional.is_empty() {
        let of = ["tests/incr-edits", "tests/incr-reads"];
        of[..2 - usize::from(edits_alone)]
            .iter()
            .map(|d| root.join(d))
            .collect()
    } else {
        args.positional.iter().map(PathBuf::from).collect()
    };
    let mut files = Vec::new();
    for i in &inputs {
        if i.is_dir() {
            let mut fs: Vec<PathBuf> = std::fs::read_dir(i)
                .map_err(|e| format!("{}: {e}", i.display()))?
                .flatten()
                .map(|e| e.path())
                .filter(|p| p.extension().is_some_and(|x| x == "lean"))
                .collect();
            fs.sort();
            files.extend(fs);
        } else {
            files.push(i.clone());
        }
    }
    let scratch = std::env::temp_dir().join(format!("slean-incr-check-{}", std::process::id()));
    std::fs::create_dir_all(&scratch).map_err(|e| e.to_string())?;
    let mut failures = Vec::new();
    let mut texts = Vec::new();
    // (each has a directory of its own, and its programs run one after the other)
    let at_once = slean_oracle::room::at_once(2 * slean_oracle::room::GIB, 16);
    let one = |f: &PathBuf| -> Result<(String, String, bool, Result<String, String>), String> {
        let text = std::fs::read_to_string(f).map_err(|e| format!("{}: {e}", f.display()))?;
        let name = f
            .file_stem()
            .map(|s| s.to_string_lossy().to_string())
            .unwrap_or_default();
        let dir = scratch.join(&name);
        let (reads, said) = match read_claims(&text) {
            Err(e) => (true, Err(e)),
            Ok(claims) if claims.is_empty() => {
                let said = scenario(&bin, &dir, &text);
                let same = |n| format!("{n} versions, every output the same as without a snapshot");
                (false, said.map(same))
            }
            Ok(claims) => {
                let said = reads_pass(&bin, &dir, &text, &claims);
                let hold = |()| format!("{} recordings hold what they must", claims.len());
                (true, said.map(hold))
            }
        };
        Ok((name, text, reads, said))
    };
    for ran in crate::util::par_map(&files, at_once, one) {
        let (name, text, reads, said) = ran?;
        match said {
            Ok(said) => println!("{name}: {said}"),
            Err(e) => {
                println!("{name}: FAILED: {e}");
                failures.push(name.clone());
            }
        }
        if !reads {
            texts.push((name, text));
        }
    }
    if !edits_alone {
        beside(&bin, &scratch, &texts, &mut failures);
    }
    if !args.has("keep") {
        let _ = std::fs::remove_dir_all(&scratch);
    }
    if failures.is_empty() {
        Ok(())
    } else {
        Err(format!(
            "{} scenario(s) failed: {}",
            failures.len(),
            failures.join(", ")
        ))
    }
}

/// What's asked besides the scenarios: snapshots over a module, and all scenarios' second versions at once in one worker.
fn beside(bin: &Path, scratch: &Path, texts: &[(String, String)], failures: &mut Vec<String>) {
    match modules_pass(bin, &scratch.join("modules")) {
        Ok(n) => println!("modules: {n} snapshots read or refused as they must be"),
        Err(e) => {
            println!("modules: FAILED: {e}");
            failures.push("modules".into());
        }
    }
    match sessions_pass(bin, &scratch.join("sessions"), texts) {
        Ok(n) => println!(
            "sessions: {n} snapshot loads at once in one worker, every output the same as without a snapshot"
        ),
        Err(e) => {
            println!("sessions: FAILED: {e}");
            failures.push("sessions".into());
        }
    }
}

/// What a `-- reads:` line of a file says of the recording of the command after it.
#[derive(Clone, Debug, PartialEq, Eq)]
struct ReadClaim {
    /// Where that command starts.
    pos: usize,
    /// What it reads, or not.
    of: Claimed,
    reads: bool,
}

/// What a [`ReadClaim`] is about.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Claimed {
    /// The body of this constant.
    Body(String),
    /// The state of this environment extension.
    State(String),
    /// Anything outside Lean.
    Outside,
    /// Where something stands in the file, or the file's text.
    Place,
    /// The same but for the lines that the command stands on, which change only where lines above it come or go.
    Byte,
    /// The number of one of its fresh names.
    Number,
    /// A number by which the file's own auxiliary declarations are counted.
    Auxiliary,
}

impl Claimed {
    /// Whether the recorded read `r` (`["<read>", "<fingerprint>"(, "<its constant's or extension's
    /// name>")]`) is one of it.
    fn is_read(&self, r: &serde_json::Value) -> bool {
        let read = r[0].as_str().unwrap_or("");
        match self {
            Claimed::Body(name) => {
                read.ends_with("part: Body }")
                    && (read.starts_with("Consts ") || r[2].as_str() == Some(name.as_str()))
            }
            Claimed::State(name) => {
                let of_a_state = read.starts_with("Ext ") || read.starts_with("OwnExt ");
                of_a_state && r[2].as_str() == Some(name.as_str())
            }
            Claimed::Outside => read == "Volatile" || read.starts_with("IoFile "),
            Claimed::Place => ["Byte", "Position", "Label", "Volatile"].contains(&read),
            Claimed::Byte => ["Byte", "Volatile"].contains(&read),
            Claimed::Number => read == "FreshIdBase",
            Claimed::Auxiliary => read == "AuxNames",
        }
    }
}

/// The `-- reads:` lines of a scenario file, each with the first line after it that is neither
/// blank nor a comment.
fn read_claims(text: &str) -> Result<Vec<ReadClaim>, String> {
    let mut out = Vec::new();
    let mut pending: Option<(Claimed, bool)> = None;
    let mut at = 0;
    for line in text.split_inclusive('\n') {
        if let Some(claim) = line.trim_end().strip_prefix("-- reads: ") {
            let of = |p: &str| {
                let body = claim.strip_prefix(p)?.strip_prefix("body of ");
                let state = claim.strip_prefix(p)?.strip_prefix("state of ");
                body.map(|n| Claimed::Body(n.into()))
                    .or(state.map(|n| Claimed::State(n.into())))
            };
            let claimed = match (claim, of(""), of("no ")) {
                ("outside", ..) => (Claimed::Outside, true),
                ("nothing outside", ..) => (Claimed::Outside, false),
                ("a place", ..) => (Claimed::Place, true),
                ("no place", ..) => (Claimed::Place, false),
                ("a byte", ..) => (Claimed::Byte, true),
                ("no byte", ..) => (Claimed::Byte, false),
                ("a number", ..) => (Claimed::Number, true),
                ("no number", ..) => (Claimed::Number, false),
                ("an auxiliary number", ..) => (Claimed::Auxiliary, true),
                ("no auxiliary number", ..) => (Claimed::Auxiliary, false),
                (_, Some(it), _) => (it, true),
                (_, _, Some(it)) => (it, false),
                _ => {
                    return Err(format!(
                        "a claim is `[no ]body of <name>`, `[no ]state of <extension>`, `[nothing ]outside`, `a place`, `a byte`, `a number` or `an auxiliary number`, not `{claim}`"
                    ));
                }
            };
            if pending.replace(claimed).is_some() {
                return Err(format!("a claim before `{claim}` has no command"));
            }
        } else if !line.trim().is_empty()
            && !line.starts_with("--")
            && let Some((of, reads)) = pending.take()
        {
            out.push(ReadClaim { pos: at, of, reads });
        }
        at += line.len();
    }
    match pending {
        Some((of, _)) => Err(format!("the claim about {of:?} has no command")),
        None => Ok(out),
    }
}

/// spec 031 FR88, spec 043 FR5: `text` elaborated with every command's recording logged, each of
/// which must hold what `claims` says: by the interpreter alone, and with each function of a program's compiled the first
/// time that it's called.
fn reads_pass(bin: &Path, dir: &Path, text: &str, claims: &[ReadClaim]) -> Result<(), String> {
    for by in [("SLEAN_JIT", "0"), ("SLEAN_TUNE", "jit-threshold=1")] {
        reads_pass_by(by, bin, dir, text, claims)
            .map_err(|e| format!("with {}={}: {e}", by.0, by.1))?;
    }
    Ok(())
}

/// The same with the variable `by` set.
fn reads_pass_by(
    by: (&str, &str),
    bin: &Path,
    dir: &Path,
    text: &str,
    claims: &[ReadClaim],
) -> Result<(), String> {
    std::fs::create_dir_all(dir).map_err(|e| e.to_string())?;
    std::fs::write(dir.join("Scenario.lean"), text).map_err(|e| e.to_string())?;
    let log = dir.join("record.jsonl");
    let out = users_command(bin)
        .current_dir(dir)
        .arg("./Scenario.lean")
        .env("XDG_CACHE_HOME", dir.join("cache"))
        .env("SLEAN_LOG", format!("record={}", log.display()))
        .env("SLEAN_DEBUG", "record-names")
        .env(by.0, by.1)
        .output()
        .map_err(|e| format!("{}: {e}", bin.display()))?;
    if !out.status.success() {
        return Err(format!(
            "it does not elaborate:\n{}",
            String::from_utf8_lossy(&out.stdout)
        ));
    }
    let logged = std::fs::read_to_string(&log).map_err(|e| format!("{}: {e}", log.display()))?;
    let mut recordings = std::collections::HashMap::new();
    for line in logged.lines() {
        let v: serde_json::Value = serde_json::from_str(line).map_err(|e| e.to_string())?;
        if let Some(pos) = v["pos"].as_u64() {
            recordings.insert(pos as usize, v["reads"].clone());
        }
    }
    let mut wrong = Vec::new();
    for c in claims {
        let line = text[..c.pos].lines().count() + 1;
        let Some(reads) = recordings.get(&c.pos).and_then(|r| r.as_array()) else {
            return Err(format!("no recording of the command at line {line}"));
        };
        if reads.iter().any(|r| c.of.is_read(r)) != c.reads {
            let what = match &c.of {
                Claimed::Body(n) => format!("the body of `{n}`"),
                Claimed::State(n) => format!("the state of `{n}`"),
                Claimed::Outside => "anything outside".to_string(),
                Claimed::Place => "where something stands".to_string(),
                Claimed::Byte => "more than a line of its own".to_string(),
                Claimed::Number => "a fresh name's number".to_string(),
                Claimed::Auxiliary => "an auxiliary declaration's number".to_string(),
            };
            wrong.push(format!(
                "line {line}: its recording holds {} read of {what}",
                if c.reads { "no" } else { "a" },
            ));
        }
    }
    if wrong.is_empty() {
        Ok(())
    } else {
        Err(wrong.join("\n  "))
    }
}

/// One `lean` run in `dir` on `Scenario.lean`: its standard output (the messages).
fn lean(bin: &Path, dir: &Path, args: &[String], log: bool) -> Result<(String, String), String> {
    let mut cmd = users_command(bin);
    // `./`: the file's directory known to Lean (`include_str` reads a path relative to it).
    cmd.current_dir(dir).args(args).arg("./Scenario.lean");
    // A cache of the run's own, so that one run's caches do not serve another's.
    cmd.env("XDG_CACHE_HOME", dir.join("cache"));
    cmd.env("LEAN_PATH", dir);
    if log {
        cmd.env("SLEAN_LOG", "incr");
    }
    let out = cmd
        .output()
        .map_err(|e| format!("{}: {e}", bin.display()))?;
    // The messages with the exit code: a run with a snapshot fails or succeeds as one without.
    Ok((
        format!(
            "{}exit {}\n",
            String::from_utf8_lossy(&out.stdout),
            out.status.code().unwrap_or(-1)
        ),
        String::from_utf8_lossy(&out.stderr).to_string(),
    ))
}

/// A snapshot's files, by what follows its name (spec 043 FR25).
const FILES: [&str; 2] = ["", ".deps"];

fn file_of(snapshot: &Path, ending: &str) -> PathBuf {
    PathBuf::from(format!("{}{ending}", snapshot.display()))
}

/// What the log says where a run starts from nothing and no error says why (spec 015 FR77).
const OTHER_LIBRARIES: &str = "other precompiled libraries";

/// Copies all of the snapshot at `from` to `to`.
fn copy_snapshot(from: &Path, to: &Path) -> Result<(), String> {
    for ending in FILES {
        let (from, to) = (file_of(from, ending), file_of(to, ending));
        std::fs::copy(&from, &to).map_err(|e| format!("{}: {e}", from.display()))?;
    }
    Ok(())
}

/// Runs `Scenario.lean` in `dir` with the snapshot `snap`, which must be read: its messages, exit code and files must be
/// `clean`'s, a run's without one that wrote `clean.*`.
fn loads(
    bin: &Path,
    dir: &Path,
    snap: &Path,
    outs: &dyn Fn(&str) -> Vec<String>,
    clean: &str,
) -> Result<(), String> {
    let tag = snap
        .file_stem()
        .map(|s| s.to_string_lossy().to_string())
        .unwrap_or_default();
    let mut args = vec![format!("--incr-load={}", snap.display())];
    args.extend(outs(&tag));
    let (msgs, log) = lean(bin, dir, &args, true)?;
    if let Some(line) = log.lines().find(|l| l.contains(OTHER_LIBRARIES)) {
        return Err(format!("{tag}: not read: {line}"));
    }
    if msgs != clean {
        return Err(format!(
            "{tag}: messages differ\n--- with it\n{msgs}{log}--- without\n{clean}"
        ));
    }
    for ext in [".olean", ".olean.server", ".olean.private", ".ilean"] {
        let a = std::fs::read(dir.join(format!("{tag}{ext}"))).ok();
        let b = std::fs::read(dir.join(format!("clean{ext}"))).ok();
        if a != b {
            return Err(format!("{tag}: {ext} differs"));
        }
    }
    Ok(())
}

/// spec 043 FR8: runs `Scenario.lean` in `dir` with the snapshot `snap`, which must end the run with an error that has `why`
/// in it, and with nothing said of the file.
fn refused(bin: &Path, dir: &Path, snap: &Path, why: &str) -> Result<(), String> {
    let args = [format!("--incr-load={}", snap.display())];
    let (msgs, err) = lean(bin, dir, &args, false)?;
    match msgs == "exit 1\n" && err.contains(why) {
        true => Ok(()),
        false => Err(format!(
            "{}: not refused because \"{why}\":\n{msgs}{err}",
            snap.display()
        )),
    }
}

/// spec 043 FR8, FR24: made from the snapshot `snap`: a copy of it, which is read, with the messages, exit code and
/// files of a run without one; and two that must end the run: its modules' list gone, a byte of its region changed.
fn check_unreadable(
    bin: &Path,
    dir: &Path,
    snap: &Path,
    outs: &dyn Fn(&str) -> Vec<String>,
    clean_msgs: &str,
) -> Result<(), String> {
    let io = |e: std::io::Error| e.to_string();
    let copy = |tag: &str| {
        let to = dir.join(format!("{tag}.incr"));
        copy_snapshot(snap, &to).map(|()| to)
    };
    loads(bin, dir, &copy("copied")?, outs, clean_msgs)?;
    let gone = copy("no-deps")?;
    std::fs::remove_file(file_of(&gone, ".deps")).map_err(io)?;
    refused(bin, dir, &gone, "no such file or directory")?;
    let damaged = copy("damaged")?;
    let mut bytes = std::fs::read(&damaged).map_err(io)?;
    let mid = bytes.len() / 2;
    bytes[mid] ^= 0x5a;
    std::fs::write(&damaged, &bytes).map_err(io)?;
    refused(bin, dir, &damaged, "changed since")
}

/// spec 043 FR25: snapshots over a module of the check's own, in two versions, an `.olean` and a `.slean`. Each is read over
/// its own version, whatever other file has been there meanwhile, and ends the run over the other's; the list of modules that
/// the other's save has left beside it is no matter. What a run says of the module is worked out by hand. (Red first: the
/// region's pointers led into the bytes that the module's file had by then, and the process died.)
fn modules_pass(bin: &Path, dir: &Path) -> Result<usize, String> {
    let io = |e: std::io::Error| e.to_string();
    let mut checked = 0;
    for kind in ["olean", "slean"] {
        let dir = dir.join(kind);
        std::fs::create_dir_all(&dir).map_err(io)?;
        let module = dir.join(format!("Dep.{kind}"));
        // (what comes first in the second version moves everything after it)
        let versions = [
            "def value := 1\ntheorem value_is : value = 1 := rfl\n",
            "def first := \"what comes after it moves\"\ndef value := 2\ntheorem value_is : value = 2 := rfl\n",
        ];
        let compile = |text: &str| -> Result<(), String> {
            std::fs::write(dir.join("Dep.lean"), text).map_err(io)?;
            let out = users_command(bin)
                .current_dir(&dir)
                .env("XDG_CACHE_HOME", dir.join("cache"))
                .args(["-o", &module.display().to_string(), "Dep.lean"])
                .output()
                .map_err(io)?;
            match out.status.success() {
                true => Ok(()),
                false => Err(String::from_utf8_lossy(&out.stdout).to_string()),
            }
        };
        let text = |proof: &str| {
            format!(
                "import Dep\n\ntheorem edited : 1 = 1 := by\n  {proof}\n\n#eval value\n#check value_is\n"
            )
        };
        let outs = |tag: &str| {
            let o = |ext| dir.join(format!("{tag}.{ext}")).display().to_string();
            vec!["-o".into(), o("olean"), "-i".into(), o("ilean")]
        };
        let src = dir.join("Scenario.lean");
        let says = |n: usize| format!("{n}\nvalue_is : value = {n}\nexit 0\n");
        let clean = |n: usize| -> Result<String, String> {
            let (msgs, _) = lean(bin, &dir, &outs("clean"), false)?;
            match msgs == says(n) {
                true => Ok(msgs),
                false => Err(format!("a run without a snapshot says\n{msgs}")),
            }
        };
        // The module's file as it is in its version `v`: another file with those bytes.
        let there = |bytes: &[u8]| -> Result<(), String> {
            let new = dir.join("new");
            std::fs::write(&new, bytes).map_err(io)?;
            std::fs::rename(&new, &module).map_err(io)
        };
        // A snapshot over each version, and both read back over their own.
        let (mut snaps, mut files) = (Vec::new(), Vec::new());
        for (i, version) in versions.iter().enumerate() {
            compile(version)?;
            files.push(std::fs::read(&module).map_err(io)?);
            std::fs::write(&src, text("rfl")).map_err(io)?;
            let snap = dir.join(format!("over-{}.incr", i + 1));
            lean(
                bin,
                &dir,
                &[format!("--incr-save={}", snap.display())],
                false,
            )?;
            std::fs::write(&src, text("skip; rfl")).map_err(io)?;
            loads(bin, &dir, &snap, &outs, &clean(i + 1)?)?;
            snaps.push(snap);
            checked += 1;
        }
        for v in [0, 1] {
            there(&files[v])?;
            let clean = clean(v + 1)?;
            let (own, other) = (&snaps[v], &snaps[1 - v]);
            let mixed = dir.join(format!("mixed-{v}.incr"));
            std::fs::copy(own, &mixed).map_err(io)?;
            std::fs::copy(file_of(other, ".deps"), file_of(&mixed, ".deps")).map_err(io)?;
            for snap in [own, &mixed] {
                loads(bin, &dir, snap, &outs, &clean)?;
            }
            refused(bin, &dir, other, "changed since it was saved")?;
            checked += 3;
        }
        for (i, proof) in ["rfl", "exact rfl"].iter().enumerate() {
            std::fs::write(dir.join(format!("Saves{i}.lean")), text(proof)).map_err(io)?;
        }
        checked += loads_beside_saves(bin, &dir, &snaps[1], &says(2))?;
    }
    Ok(checked + one_pack_of_two_names(bin, &dir.join("two-names"))?)
}

/// spec 017 FR54, FR82: a snapshot over the modules `A` and `B` of one package pack, which the packages `a` and `b` have as
/// theirs, links to one file, as the CDN's of a workspace. A run that saves goes through the pack's rows once, and the
/// snapshot is read; once `b`'s file is another pack it isn't, whose `B` a run without one has. What a run says is worked out by
/// hand.
fn one_pack_of_two_names(bin: &Path, dir: &Path) -> Result<usize, String> {
    use slean_pack::{cdn::install::PACK_FILE, merge, raw::Pack};
    let io = |e: std::io::Error| e.to_string();
    let of = |package: &str| dir.join(package).join("lib/lean");
    // `B` holds `b`; and what comes first in the second version moves everything after it.
    let pack = |version: &str, first: &str, b: usize| -> Result<PathBuf, String> {
        let dir = dir.join(version);
        std::fs::create_dir_all(&dir).map_err(io)?;
        let texts = [
            ("A", "def a := 1\n".to_string()),
            (
                "B",
                format!("{first}def b := {b}\ntheorem b_is : b = {b} := rfl\n"),
            ),
        ];
        let mut packs = Vec::new();
        for (m, text) in texts {
            std::fs::write(dir.join(format!("{m}.lean")), text).map_err(io)?;
            let args = ["-o", &format!("{m}.slean"), &format!("{m}.lean")].map(String::from);
            plain_run(bin, &dir, &args)?;
            let bytes = std::fs::read(dir.join(format!("{m}.slean"))).map_err(io)?;
            packs.push(Pack::of_bytes(bytes).map_err(|e| e.to_string())?);
        }
        let raw = merge::package(&packs.iter().collect::<Vec<_>>()).map_err(|e| e.to_string())?;
        let at = dir.join(PACK_FILE);
        std::fs::write(&at, raw).map_err(io)?;
        Ok(at)
    };
    let first = pack("first", "", 2)?;
    let second = pack("second", "def first := \"what comes after it moves\"\n", 5)?;
    let there = |package: &str, pack: &Path| -> Result<PathBuf, String> {
        std::fs::create_dir_all(of(package)).map_err(io)?;
        let (new, at) = (of(package).join("new"), of(package).join(PACK_FILE));
        std::fs::hard_link(pack, &new).map_err(io)?;
        std::fs::rename(&new, &at).map_err(io)?;
        Ok(at)
    };
    let arts = |at: PathBuf| serde_json::json!([[at], []]);
    let setup = serde_json::json!({
        "name": "Scenario", "isModule": false, "options": {}, "plugins": [], "dynlibs": [],
        "importArts": {"A": arts(there("a", &first)?), "B": arts(there("b", &first)?)},
    });
    std::fs::write(dir.join("setup.json"), setup.to_string()).map_err(io)?;
    let says = |b: usize| format!("{}\nb_is : b = {b}\nexit 0\n", 1 + b);
    let run = |args: &[&str], log: bool| {
        let mut args: Vec<String> = args.iter().map(|a| a.to_string()).collect();
        args.push("--setup=setup.json".into());
        lean(bin, dir, &args, log)
    };
    let expect = |what: &str, said: &str, as_it_is: &str| match said == as_it_is {
        true => Ok(()),
        false => Err(format!("{what} says\n{said}where this stands:\n{as_it_is}")),
    };
    let text = |proof: &str| {
        let text = format!(
            "import A\nimport B\n\ntheorem edited : 1 = 1 := by\n  {proof}\n\n#eval a + b\n#check b_is\n"
        );
        std::fs::write(dir.join("Scenario.lean"), text).map_err(io)
    };
    text("rfl")?;
    let (said, log) = run(&["--incr-save=two.incr"], true)?;
    expect("the run that saves", &said, &says(2))?;
    // (the library's, and this one)
    if !log.contains(" objects of 2 packs' memos indexed") {
        return Err(format!(
            "the rows of two packs aren't gone through once each:\n{log}"
        ));
    }
    text("skip; rfl")?;
    let (said, _) = run(&["--incr-load=two.incr"], false)?;
    expect("a run with the snapshot", &said, &says(2))?;
    there("b", &second)?;
    let (said, _) = run(&[], false)?;
    expect("a run over the other pack", &said, &says(5))?;
    let (said, why) = run(&["--incr-load=two.incr"], false)?;
    match said == "exit 1\n" && why.contains("changed since it was saved") {
        true => Ok(3),
        false => Err(format!(
            "not refused, though `B` is of another pack:\n{said}{why}"
        )),
    }
}

/// How many `lean` runs the next one has going at once.
const AT_ONCE: usize = 8;

/// spec 043 FR25: loads of the snapshot at a place, a copy of `first`, where two runs, of `Saves0.lean` and `Saves1.lean`,
/// save theirs again and again: each says `says`, whichever is there as it's read. The loads there were.
fn loads_beside_saves(bin: &Path, dir: &Path, first: &Path, says: &str) -> Result<usize, String> {
    let snap = dir.join("busy.incr");
    copy_snapshot(first, &snap)?;
    let runs: Vec<Option<usize>> = (0..AT_ONCE * 8)
        .map(|n| (n % 4 == 0).then_some(n / 4 % 2))
        .collect();
    let run = |saves: &Option<usize>| match saves {
        Some(i) => {
            let args = [
                format!("Saves{i}.lean"),
                format!("--incr-save={}", snap.display()),
            ];
            let said = plain_run(bin, dir, &args)?;
            (said == says)
                .then_some(())
                .ok_or_else(|| format!("a run that saves says\n{said}"))
        }
        None => {
            let args = [format!("--incr-load={}", snap.display())];
            let (msgs, log) = lean(bin, dir, &args, true)?;
            let whole = msgs == says && !log.contains(OTHER_LIBRARIES);
            whole.then_some(()).ok_or_else(|| {
                format!("beside saves it says\n{msgs}where this stands:\n{says}{log}")
            })
        }
    };
    par_map(&runs, AT_ONCE, run)
        .into_iter()
        .collect::<Result<Vec<()>, _>>()?;
    Ok(runs.iter().filter(|saves| saves.is_none()).count())
}

/// The largest snapshot a scenario may save (spec 017 FR54): one over the core library's pack copied
/// the library whole (333 MB for a file importing nothing, 1,394 MB for `import Lean`); referring to
/// its rows, 27 MB and 81 MB (stock Lean's `import Lean` header snapshot: 67 MB).
const SNAPSHOT_SIZE_BOUND: u64 = 128 << 20;

/// Runs one scenario in `dir`; the number of versions checked.
fn scenario(bin: &Path, dir: &Path, text: &str) -> Result<usize, String> {
    let (first, rest) = versions(text)?;
    let given = given(text);
    std::fs::create_dir_all(dir).map_err(|e| e.to_string())?;
    let src = dir.join("Scenario.lean");
    let snap = dir.join("snap.incr");
    let save = |t: &str| -> Result<(), String> {
        std::fs::write(&src, t).map_err(|e| e.to_string())?;
        let save = [format!("--incr-save={}", snap.display())];
        lean(bin, dir, &[&given[..], &save].concat(), false)?;
        Ok(())
    };
    save(&first)?;
    // spec 014 FR98: the snapshot that each version goes on from and saves again.
    let passed_on = dir.join("passed_on.incr");
    copy_snapshot(&snap, &passed_on)?;
    // spec 043 FR2: the first version's header snapshot (`--incr-header-save`), which every later
    // version loads too: its header reused, its commands elaborated again.
    let header = dir.join("header.incr");
    let of_header = [format!("--incr-header-save={}", header.display())];
    lean(bin, dir, &[&given[..], &of_header].concat(), false)?;
    // spec 017 FR54: snapshots over the core library's pack refer to its rows: a
    // scenario's are tens of MB, not the library copied (hundreds of MB to GB).
    for p in [&snap, &header] {
        let size = std::fs::metadata(p).map(|m| m.len()).unwrap_or(0);
        if size > SNAPSHOT_SIZE_BOUND {
            return Err(format!(
                "{}: {} MB, more than {} MB: the imports were copied",
                p.display(),
                size >> 20,
                SNAPSHOT_SIZE_BOUND >> 20
            ));
        }
    }
    for (k, (t, expect)) in rest.iter().enumerate() {
        let v = k + 2;
        std::fs::write(&src, t).map_err(|e| e.to_string())?;
        let outs = |tag: &str| {
            let o = dir.join(format!("{tag}.olean"));
            let outs = [
                "-o".to_string(),
                o.display().to_string(),
                "-i".to_string(),
                dir.join(format!("{tag}.ilean")).display().to_string(),
            ];
            [&given[..], &outs].concat()
        };
        let mut incr_args = vec![format!("--incr-load={}", snap.display())];
        incr_args.extend(outs("incr"));
        let (incr_msgs, log) = lean(bin, dir, &incr_args, true)?;
        let (clean_msgs, _) = lean(bin, dir, &outs("clean"), false)?;
        let spliced = log.contains("slean incr: spliced");
        match (expect, spliced) {
            (Expect::Spliced, false) => {
                let why = log
                    .lines()
                    .find(|l| l.contains("declined"))
                    .unwrap_or("no decision");
                return Err(format!(
                    "version {v}: expected the cut-off to splice; {why}"
                ));
            }
            (Expect::Declined, true) => {
                return Err(format!(
                    "version {v}: expected the cut-off to decline, it spliced"
                ));
            }
            _ => {}
        }
        if incr_msgs != clean_msgs {
            return Err(format!(
                "version {v}: messages differ\n--- with the snapshot\n{incr_msgs}--- without\n{clean_msgs}"
            ));
        }
        let mut header_args = vec![format!("--incr-load={}", header.display())];
        header_args.extend(outs("header"));
        let (header_msgs, _) = lean(bin, dir, &header_args, false)?;
        if header_msgs != clean_msgs {
            return Err(format!(
                "version {v}: messages differ\n--- with the header snapshot\n{header_msgs}--- without\n{clean_msgs}"
            ));
        }
        let on = ["load", "save"].map(|what| format!("--incr-{what}={}", passed_on.display()));
        let (msgs, _) = lean(bin, dir, &[&given[..], &on].concat(), false)?;
        if msgs != clean_msgs {
            return Err(format!(
                "version {v}: messages differ\n--- with the snapshot that was passed on\n{msgs}--- without\n{clean_msgs}"
            ));
        }
        for tag in ["incr", "header"] {
            for ext in [".olean", ".olean.server", ".olean.private", ".ilean"] {
                let a = std::fs::read(dir.join(format!("{tag}{ext}"))).ok();
                let b = std::fs::read(dir.join(format!("clean{ext}"))).ok();
                if a != b {
                    return Err(format!("version {v}: {ext} differs ({tag} snapshot)"));
                }
            }
        }
        if k == 0 {
            check_unreadable(bin, dir, &snap, &outs, &clean_msgs)
                .map_err(|e| format!("version {v}: {e}"))?;
        }
        save(t)?;
    }
    Ok(rest.len() + 1)
}

/// The answers a worker wrote on `r` (`{"id": …, "exit": …, "stdout": n, "stderr": m}` and the
/// outputs' bytes after it, or `{"id": …, "declined": why}`), by request id; read until the
/// stream ends.
fn read_answers(r: impl Read) -> HashMap<u64, Result<(i64, Vec<u8>, Vec<u8>), String>> {
    let mut r = BufReader::new(r);
    let mut out = HashMap::new();
    loop {
        let mut line = String::new();
        if !matches!(r.read_line(&mut line), Ok(n) if n > 0) {
            break;
        }
        let Ok(v) = serde_json::from_str::<serde_json::Value>(&line) else {
            continue;
        };
        let Some(id) = v.get("id").and_then(|i| i.as_u64()) else {
            continue;
        };
        if let Some(why) = v.get("declined") {
            out.insert(id, Err(why.as_str().unwrap_or("declined").to_string()));
            continue;
        }
        let len = |k: &str| v.get(k).and_then(|n| n.as_u64()).unwrap_or(0) as usize;
        let (lo, le) = (len("stdout"), len("stderr"));
        let mut so = vec![0u8; lo];
        let mut se = vec![0u8; le];
        if r.read_exact(&mut so).is_err() || r.read_exact(&mut se).is_err() {
            break;
        }
        let exit = v.get("exit").and_then(|e| e.as_i64()).unwrap_or(-1);
        out.insert(id, Ok((exit, so, se)));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 043 FR11: a worker's answers are read by id, outputs and declines alike.
    #[test]
    fn answers_are_read_by_id() {
        let mut bytes = Vec::new();
        bytes.extend_from_slice(b"{\"id\": 7, \"exit\": 1, \"stdout\": 3, \"stderr\": 2}\nabcde");
        bytes.extend_from_slice(b"{\"id\": 3, \"declined\": \"the worker retires\"}\n");
        let a = read_answers(&bytes[..]);
        assert_eq!(a[&7], Ok((1, b"abc".to_vec(), b"de".to_vec())));
        assert_eq!(a[&3], Err("the worker retires".to_string()));
    }

    /// spec 043 FR5: each `-- reads:` line is about the first command after it, past blank lines and
    /// comments; one that says nothing known, or is about no command, is an error.
    #[test]
    fn read_claims_are_about_the_next_command() {
        let text = "def a := 1\n-- reads: body of t\n-- why\n\n#print a\n-- reads: no body of A.t\n#check a\n";
        let claim = |pos, name: &str, reads| ReadClaim {
            pos,
            of: Claimed::Body(name.into()),
            reads,
        };
        assert_eq!(
            read_claims(text),
            Ok(vec![claim(39, "t", true), claim(73, "A.t", false)])
        );
        assert_eq!(&text[39..45], "#print");
        assert_eq!(read_claims("def a := 1\n"), Ok(vec![]));
        let state =
            read_claims("-- reads: state of X.ext\n#a\n-- reads: no state of X.ext\n#b\n").unwrap();
        assert!(state.iter().all(|c| c.of == Claimed::State("X.ext".into())));
        assert_eq!((state[0].reads, state[1].reads), (true, false));
        assert!(read_claims("-- reads: everything\n#print a\n").is_err());
        assert!(read_claims("-- reads: body of t\n").is_err());
        let outside = "-- reads: outside\n#a\n-- reads: nothing outside\n#b\n";
        let claims = read_claims(outside).unwrap();
        assert!(claims.iter().all(|c| c.of == Claimed::Outside));
        assert_eq!((claims[0].reads, claims[1].reads), (true, false));
    }

    /// spec 043 FR1: a scenario file's versions, each with what its marker asks.
    #[test]
    fn versions_split_at_their_markers() {
        let text = "a\n-- incr-edits: next version (spliced)\nb\nc\n-- incr-edits: next version (declined)\nd\n";
        let (first, rest) = versions(text).unwrap();
        assert_eq!(first, "a\n");
        assert_eq!(
            rest,
            vec![
                ("b\nc\n".to_string(), Expect::Spliced),
                ("d\n".to_string(), Expect::Declined)
            ]
        );
        assert!(versions("a\n").is_err());
        assert!(versions("a\n-- incr-edits: next version\nb\n").is_err());
    }
}

/// One fresh `lean` run in `cwd` with `args` (the file among them), the proof-term cache off (a
/// run filling it changes what a later one writes): its standard output then its exit code.
fn plain_run(bin: &Path, cwd: &Path, args: &[String]) -> Result<String, String> {
    let out = users_command(bin)
        .current_dir(cwd)
        .args(args)
        .env("LEAN_PATH", cwd)
        .env("XDG_CACHE_HOME", cwd.join("cache"))
        .env("SLEAN_PROOF_CACHE", "0")
        .output()
        .map_err(|e| format!("{}: {e}", bin.display()))?;
    Ok(format!(
        "{}exit {}\n",
        String::from_utf8_lossy(&out.stdout),
        out.status.code().unwrap_or(-1)
    ))
}

/// spec 043 FR2, spec 044 FR3: each scenario's second version elaborated with `--incr-load` of its
/// first version's snapshot, all of them at once (twice over) as sessions of one
/// `lean --lake-worker`, as Lake builds a workspace's modules: each answer's messages, exit code
/// and files must be the version's run without a snapshot's (two sessions loading snapshots at
/// once shared the cut-off's state, which wrote wrong `.ilean` files). Returns the loads checked.
fn sessions_pass(bin: &Path, dir: &Path, scenarios: &[(String, String)]) -> Result<usize, String> {
    use std::io::Write as _;
    std::fs::create_dir_all(dir).map_err(|e| e.to_string())?;
    let s = |p: &Path| p.display().to_string();
    let mut expected = Vec::new();
    for (name, text) in scenarios {
        let (first, rest) = versions(text)?;
        let given = given(text);
        let d = dir.join(name);
        std::fs::create_dir_all(&d).map_err(|e| e.to_string())?;
        let src = d.join("Scenario.lean");
        let snap = d.join("snap.incr");
        std::fs::write(&src, &first).map_err(|e| e.to_string())?;
        let save = [s(&src), format!("--incr-save={}", s(&snap))];
        plain_run(bin, dir, &[&given[..], &save].concat())?;
        std::fs::write(&src, &rest[0].0).map_err(|e| e.to_string())?;
        let [olean, ilean] = ["clean.olean", "clean.ilean"].map(|f| s(&d.join(f)));
        let run = [s(&src), "-o".into(), olean, "-i".into(), ilean];
        let clean = plain_run(bin, dir, &[&given[..], &run].concat())?;
        expected.push((name.clone(), d, clean, given));
    }
    let n = expected.len();
    let mut child = users_command(bin)
        .arg("--lake-worker")
        .arg("65536")
        .arg(n.max(1).to_string())
        .current_dir(dir)
        .env("XDG_CACHE_HOME", dir.join("cache"))
        .env("SLEAN_PROOF_CACHE", "0")
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .spawn()
        .map_err(|e| format!("{} --lake-worker: {e}", bin.display()))?;
    let mut stdin = child.stdin.take().ok_or("the worker's input")?;
    let mut stdout = std::io::BufReader::new(child.stdout.take().ok_or("the worker's output")?);
    let mut ready = String::new();
    std::io::BufRead::read_line(&mut stdout, &mut ready).map_err(|e| e.to_string())?;
    if ready.trim_end() != "ready" {
        return Err(format!("the worker said {ready:?}"));
    }
    let rounds = 2;
    for round in 0..rounds {
        for (k, (_, d, _, given)) in expected.iter().enumerate() {
            let [olean, ilean] = ["olean", "ilean"].map(|e| s(&d.join(format!("s{round}.{e}"))));
            let load = format!("--incr-load={}", s(&d.join("snap.incr")));
            let run = [
                s(&d.join("Scenario.lean")),
                load,
                "-o".into(),
                olean,
                "-i".into(),
                ilean,
            ];
            let argv = [&given[..], &run].concat();
            let req = serde_json::json!({
                "id": round * n + k,
                "argv": argv,
                "cwd": s(dir),
                "env": [],
            });
            writeln!(stdin, "{req}").map_err(|e| e.to_string())?;
        }
    }
    drop(stdin);
    let answers = read_answers(&mut stdout);
    let _ = child.wait();
    for round in 0..rounds {
        for (k, (name, d, clean, _)) in expected.iter().enumerate() {
            let tag = format!("s{round}");
            let (exit, so, err) = answers
                .get(&((round * n + k) as u64))
                .ok_or_else(|| format!("{name}: no answer"))?
                .clone()
                .map_err(|why| format!("{name}: declined: {why}"))?;
            let msgs = format!("{}exit {exit}\n", String::from_utf8_lossy(&so));
            if &msgs != clean {
                return Err(format!(
                    "{name} (round {round}): messages differ\n--- as a session\n{msgs}{}--- without a snapshot\n{clean}",
                    String::from_utf8_lossy(&err)
                ));
            }
            for ext in [".olean", ".olean.server", ".olean.private", ".ilean"] {
                let a = std::fs::read(d.join(format!("{tag}{ext}"))).ok();
                let b = std::fs::read(d.join(format!("clean{ext}"))).ok();
                if a != b {
                    return Err(format!("{name} (round {round}): {ext} differs"));
                }
            }
        }
    }
    Ok(rounds * n)
}
