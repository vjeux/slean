//! `cargo xtask incr-check`: spec 043's cut-off against a run without a snapshot. Each scenario
//! file (tests/incr-edits) holds the versions of one file, between `-- incr-edits: next version`
//! lines, each marked `(spliced)` when the cut-off must give back the commands after its edit
//! and `(declined)` when it must not. The first version is elaborated with `--incr-save`; each
//! next one with `--incr-load` of the last version's snapshot, then without, and every output
//! (`.olean` parts, `.ilean`, the messages) must be the same; then its own snapshot is saved for
//! the next, as Lake's background save does (spec 043 DEC-6). Then every scenario's second version
//! is elaborated with `--incr-load` again, all of them at once as sessions of one
//! `lean --lake-worker` (spec 044), as Lake builds modules, each against its run without a
//! snapshot. A file of `-- reads:` lines (tests/incr-reads) holds what its commands' recordings
//! must hold, and must not, instead: what the cut-off decides by.
use crate::util::{Args, par_map, repo_root};
use std::path::{Path, PathBuf};
use std::process::Command;

pub const USAGE: &str = "  incr-check [--slean BIN] [--keep] [--lake] <file or dir>...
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
      of <name>`, it must hold none; after `-- reads: outside`, it must say that the command
      reached outside Lean, and after `-- reads: nothing outside` that it did not. --keep leaves the scratch directory. BIN defaults to
      target/slean-toolchain/bin/lean.
      Then snapshots over a module of the check's own (spec 043 FR25): copied whole they're read;
      with any file of theirs another snapshot's, sealed as well, they're none, and so they are
      once the module's file holds something else, as an `.olean` and as a `.slean`. Put together
      from two in every way, and loaded beside runs that save there all the time, they give the
      messages of a run without one.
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

pub fn run_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = Args::parse(args, &["slean"])?;
    args.check(&["slean", "keep", "lake"])?;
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
    let inputs: Vec<PathBuf> = if args.positional.is_empty() {
        vec![root.join("tests/incr-edits"), root.join("tests/incr-reads")]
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
    for f in &files {
        let text = std::fs::read_to_string(f).map_err(|e| format!("{}: {e}", f.display()))?;
        let name = f
            .file_stem()
            .map(|s| s.to_string_lossy().to_string())
            .unwrap_or_default();
        let claims = match read_claims(&text) {
            Ok(c) => c,
            Err(e) => {
                println!("{name}: FAILED: {e}");
                failures.push(name);
                continue;
            }
        };
        if !claims.is_empty() {
            match reads_pass(&bin, &scratch.join(&name), &text, &claims) {
                Ok(()) => println!("{name}: {} recordings hold what they must", claims.len()),
                Err(e) => {
                    println!("{name}: FAILED: {e}");
                    failures.push(name);
                }
            }
            continue;
        }
        match scenario(&bin, &scratch.join(&name), &text) {
            Ok(n) => println!("{name}: {n} versions, every output the same as without a snapshot"),
            Err(e) => {
                println!("{name}: FAILED: {e}");
                failures.push(name.clone());
            }
        }
        texts.push((name, text));
    }
    match modules_pass(&bin, &scratch.join("modules")) {
        Ok(n) => println!("modules: {n} snapshots read or refused as they must be"),
        Err(e) => {
            println!("modules: FAILED: {e}");
            failures.push("modules".into());
        }
    }
    match sessions_pass(&bin, &scratch.join("sessions"), &texts) {
        Ok(n) => println!(
            "sessions: {n} snapshot loads at once in one worker, every output the same as without a snapshot"
        ),
        Err(e) => {
            println!("sessions: FAILED: {e}");
            failures.push("sessions".into());
        }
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
    /// Anything outside Lean.
    Outside,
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
            Claimed::Outside => read == "Volatile" || read.starts_with("IoFile "),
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
            let body = |p: &str| claim.strip_prefix(p).map(|n| Claimed::Body(n.to_string()));
            let claimed = match (claim, body("body of "), body("no body of ")) {
                ("outside", ..) => (Claimed::Outside, true),
                ("nothing outside", ..) => (Claimed::Outside, false),
                (_, Some(b), _) => (b, true),
                (_, _, Some(b)) => (b, false),
                _ => {
                    return Err(format!(
                        "a claim is `[no ]body of <name>` or `[nothing ]outside`, not `{claim}`"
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
/// which must hold what `claims` says.
fn reads_pass(bin: &Path, dir: &Path, text: &str, claims: &[ReadClaim]) -> Result<(), String> {
    std::fs::create_dir_all(dir).map_err(|e| e.to_string())?;
    std::fs::write(dir.join("Scenario.lean"), text).map_err(|e| e.to_string())?;
    let log = dir.join("record.jsonl");
    let out = Command::new(bin)
        .current_dir(dir)
        .arg("./Scenario.lean")
        .env("XDG_CACHE_HOME", dir.join("cache"))
        .env("SLEAN_LOG", format!("record={}", log.display()))
        .env("SLEAN_DEBUG", "record-names")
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
                Claimed::Outside => "anything outside".to_string(),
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
    let mut cmd = Command::new(bin);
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
const FILES: [&str; 5] = ["", ".seal", ".deps", ".packs", ".libraries"];

fn file_of(snapshot: &Path, ending: &str) -> PathBuf {
    PathBuf::from(format!("{}{ending}", snapshot.display()))
}

/// Copies all of the snapshot at `from` to `to`.
fn copy_snapshot(from: &Path, to: &Path) -> Result<(), String> {
    for ending in FILES {
        let (from, to) = (file_of(from, ending), file_of(to, ending));
        std::fs::copy(&from, &to).map_err(|e| format!("{}: {e}", from.display()))?;
    }
    Ok(())
}

/// Runs `Scenario.lean` in `dir` with the snapshot `snap`, which must be read (`why` none), or be none for a reason that
/// contains `why`; its messages, exit code and files must be `clean`'s, a run's without one that wrote `clean.*`.
fn loads(
    bin: &Path,
    dir: &Path,
    snap: &Path,
    why: Option<&str>,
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
    let refused = log
        .lines()
        .find(|l| l.contains("the snapshot was not read"));
    match (why, refused) {
        (None, None) => {}
        (Some(why), Some(line)) if line.contains(why) => {}
        (None, Some(line)) => return Err(format!("{tag}: not read: {line}")),
        (Some(why), _) => {
            return Err(format!("{tag}: not refused because \"{why}\":\n{log}"));
        }
    }
    if msgs != clean {
        return Err(format!(
            "{tag}: messages differ\n--- with it\n{msgs}--- without\n{clean}"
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

/// spec 043 FR8, FR24: made from the snapshot `snap`: a copy of it, which is read, and three that must be no snapshot:
/// one of its files gone, a byte of its region changed, its packs' content ids others. The messages, exit code and
/// files of each run are those of a run without one.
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
    loads(bin, dir, &copy("copied")?, None, outs, clean_msgs)?;
    let gone = copy("no-deps")?;
    std::fs::remove_file(file_of(&gone, ".deps")).map_err(io)?;
    let damaged = copy("damaged")?;
    let mut bytes = std::fs::read(&damaged).map_err(io)?;
    let mid = bytes.len() / 2;
    bytes[mid] ^= 0x5a;
    std::fs::write(&damaged, &bytes).map_err(io)?;
    let other = copy("changed-pack")?;
    let mut packs = std::fs::read(file_of(&other, ".packs")).map_err(io)?;
    // (the first digit of the first pack's content id)
    let digit = packs.first_mut().ok_or("a snapshot over no pack")?;
    *digit = if *digit == b'0' { b'1' } else { b'0' };
    std::fs::write(file_of(&other, ".packs"), packs).map_err(io)?;
    for (snap, why) in [
        (gone, "no such file"),
        (damaged, "did not save"),
        (other, "its packs file is another"),
    ] {
        loads(bin, dir, &snap, Some(why), outs, clean_msgs)?;
    }
    Ok(())
}

/// spec 043 FR25: snapshots over a module of the check's own, in two versions: one with a file of the other version's
/// snapshot, each of them sealed, is none, whichever file it is; and so is each once the module's own file, an
/// `.olean` or a `.slean`, is the other version. What a run says of the module is worked out by hand. (Red first: the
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
            let out = Command::new(bin)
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
            loads(bin, &dir, &snap, None, &outs, &clean(i + 1)?)?;
            snaps.push(snap);
            checked += 1;
        }
        // (the module's second version is there now)
        let clean = clean(2)?;
        loads(bin, &dir, &snaps[0], Some("changed since"), &outs, &clean)?;
        checked += 1;
        for ending in FILES {
            let (its, others) = (file_of(&snaps[1], ending), file_of(&snaps[0], ending));
            let same = std::fs::read(&its).map_err(io)? == std::fs::read(&others).map_err(io)?;
            let mixed = dir.join(format!("mixed{}.incr", ending.replace('.', "-")));
            copy_snapshot(&snaps[1], &mixed)?;
            std::fs::copy(&others, file_of(&mixed, ending)).map_err(io)?;
            let why = match ending {
                _ if same => None,
                "" => Some("did not save"),
                ".seal" if kind == "olean" => Some("changed since"),
                _ => Some("file is another"),
            };
            loads(bin, &dir, &mixed, why, &outs, &clean)?;
            checked += 1;
        }
        checked += mixed_loads(bin, &dir, (&module, &files), &snaps, &says)?;
        for (i, proof) in ["rfl", "exact rfl"].iter().enumerate() {
            std::fs::write(dir.join(format!("Saves{i}.lean")), text(proof)).map_err(io)?;
        }
        checked += loads_beside_saves(bin, &dir, &says(2))?;
    }
    Ok(checked)
}

/// How many `lean` runs the next two have going at once.
const AT_ONCE: usize = 8;

/// spec 043 FR25: whatever a snapshot's files are, a run that's given it says what one without says (`says`, of the module's
/// first version or its second). They're put together from the two snapshots `snaps` in every way, over each of the
/// `versions` of the file `module`, stored over it in place, its time put back. The loads there were.
fn mixed_loads(
    bin: &Path,
    dir: &Path,
    (module, versions): (&Path, &[Vec<u8>]),
    snaps: &[PathBuf],
    says: &(dyn Fn(usize) -> String + Sync),
) -> Result<usize, String> {
    let io = |e: std::io::Error| e.to_string();
    let time = std::fs::metadata(module)
        .and_then(|m| m.modified())
        .map_err(io)?;
    let ways: Vec<usize> = (0..1 << FILES.len()).collect();
    for (v, version) in versions.iter().enumerate() {
        std::fs::write(module, version).map_err(io)?;
        let file = std::fs::File::options().write(true).open(module);
        file.and_then(|f| f.set_modified(time)).map_err(io)?;
        let load = |way: &usize| -> Result<(), String> {
            let snap = dir.join(format!("way-{way}.incr"));
            for (i, ending) in FILES.iter().enumerate() {
                let from = file_of(&snaps[way >> i & 1], ending);
                std::fs::copy(from, file_of(&snap, ending)).map_err(io)?;
            }
            said(bin, dir, &snap, &says(v + 1)).map_err(|e| format!("way {way} of two: {e}"))
        };
        par_map(&ways, AT_ONCE, load)
            .into_iter()
            .collect::<Result<Vec<()>, _>>()?;
    }
    Ok(versions.len() * ways.len())
}

/// spec 043 FR25: loads of the snapshot at a place where two runs, of `Saves0.lean` and `Saves1.lean`, save theirs again
/// and again: each says `says`, whichever files are there as it reads them. The loads there were.
fn loads_beside_saves(bin: &Path, dir: &Path, says: &str) -> Result<usize, String> {
    let snap = dir.join("busy.incr");
    let runs: Vec<Option<usize>> = (0..AT_ONCE * 8)
        .map(|n| (n % 4 == 0).then_some(n / 4 % 2))
        .collect();
    let run = |saves: &Option<usize>| match saves {
        Some(i) => {
            let args = [
                format!("Saves{i}.lean"),
                format!("--incr-save={}", snap.display()),
            ];
            plain_run(bin, dir, &args).map(|_| ())
        }
        None => said(bin, dir, &snap, says),
    };
    par_map(&runs, AT_ONCE, run)
        .into_iter()
        .collect::<Result<Vec<()>, _>>()?;
    Ok(runs.iter().filter(|saves| saves.is_none()).count())
}

/// Runs `Scenario.lean` in `dir` with the snapshot `snap`, read or not: it must say `says`.
fn said(bin: &Path, dir: &Path, snap: &Path, says: &str) -> Result<(), String> {
    let args = [format!("--incr-load={}", snap.display())];
    let (msgs, log) = lean(bin, dir, &args, true)?;
    match msgs == says {
        true => Ok(()),
        false => Err(format!("it says\n{msgs}where this stands:\n{says}{log}")),
    }
}

/// The largest snapshot a scenario may save (spec 017 FR54): one over the core library's pack copied
/// the library whole (333 MB for a file importing nothing, 1,394 MB for `import Lean`); referring to
/// its rows, 27 MB and 81 MB (stock Lean's `import Lean` header snapshot: 67 MB).
const SNAPSHOT_SIZE_BOUND: u64 = 128 << 20;

/// Runs one scenario in `dir`; the number of versions checked.
fn scenario(bin: &Path, dir: &Path, text: &str) -> Result<usize, String> {
    let (first, rest) = versions(text)?;
    std::fs::create_dir_all(dir).map_err(|e| e.to_string())?;
    let src = dir.join("Scenario.lean");
    let snap = dir.join("snap.incr");
    let save = |t: &str| -> Result<(), String> {
        std::fs::write(&src, t).map_err(|e| e.to_string())?;
        lean(
            bin,
            dir,
            &[format!("--incr-save={}", snap.display())],
            false,
        )?;
        Ok(())
    };
    save(&first)?;
    // spec 043 FR2: the first version's header snapshot (`--incr-header-save`), which every later
    // version loads too: its header reused, its commands elaborated again.
    let header = dir.join("header.incr");
    lean(
        bin,
        dir,
        &[format!("--incr-header-save={}", header.display())],
        false,
    )?;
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
            vec![
                "-o".to_string(),
                o.display().to_string(),
                "-i".to_string(),
                dir.join(format!("{tag}.ilean")).display().to_string(),
            ]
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

#[cfg(test)]
mod tests {
    use super::*;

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
    let out = Command::new(bin)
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
        let d = dir.join(name);
        std::fs::create_dir_all(&d).map_err(|e| e.to_string())?;
        let src = d.join("Scenario.lean");
        let snap = d.join("snap.incr");
        std::fs::write(&src, &first).map_err(|e| e.to_string())?;
        plain_run(bin, dir, &[s(&src), format!("--incr-save={}", s(&snap))])?;
        std::fs::write(&src, &rest[0].0).map_err(|e| e.to_string())?;
        let clean = plain_run(
            bin,
            dir,
            &[
                s(&src),
                "-o".into(),
                s(&d.join("clean.olean")),
                "-i".into(),
                s(&d.join("clean.ilean")),
            ],
        )?;
        expected.push((name.clone(), d, clean));
    }
    let n = expected.len();
    let mut child = Command::new(bin)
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
        for (k, (_, d, _)) in expected.iter().enumerate() {
            let tag = format!("s{round}");
            let req = serde_json::json!({
                "id": round * n + k,
                "argv": [
                    s(&d.join("Scenario.lean")),
                    format!("--incr-load={}", s(&d.join("snap.incr"))),
                    "-o", s(&d.join(format!("{tag}.olean"))),
                    "-i", s(&d.join(format!("{tag}.ilean"))),
                ],
                "cwd": s(dir),
                "env": [],
            });
            writeln!(stdin, "{req}").map_err(|e| e.to_string())?;
        }
    }
    drop(stdin);
    let answers = crate::sessions_shuffled::read_answers(&mut stdout);
    let _ = child.wait();
    for round in 0..rounds {
        for (k, (name, d, clean)) in expected.iter().enumerate() {
            let tag = format!("s{round}");
            let (exit, so, _) = answers
                .get(&((round * n + k) as u64))
                .ok_or_else(|| format!("{name}: no answer"))?
                .clone()
                .map_err(|why| format!("{name}: declined: {why}"))?;
            let msgs = format!("{}exit {exit}\n", String::from_utf8_lossy(&so));
            if &msgs != clean {
                return Err(format!(
                    "{name} (round {round}): messages differ\n--- as a session\n{msgs}--- without a snapshot\n{clean}"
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
