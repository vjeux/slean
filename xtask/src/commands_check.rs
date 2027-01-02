//! `cargo xtask commands-check`: spec 043 FR39 asked of a project's modules: a build that gives back what the module's commands did when it was built last writes the files
//! that a build from nothing writes, and says the same. Each module is edited at random, several times in a row, and each version is built both ways.
use crate::util::{Args, par_map, run_with_budget};
use slean_base::imported::{Asked, GoesBy};
use slean_base::lean_text::{self, Kind};
use slean_base::random::Random;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

pub const USAGE: &str = "  commands-check [--slean BIN] [--jobs N] [--verbose] [--edits N] [--seed S] [--kinds LIST] [--mistakes] [--out DIR] [--project DIR --modules FILE
                 [--flags FILE] --lean-path PATH] [--exclude TEXT] [<file or dir>...]
      spec 043 FR39 over the modules of a project that FILE names, a dotted name on a line, compiled from DIR with the flags of
      --flags FILE and that LEAN_PATH: each is built, edited at random N (3) times in a row (the edits of `lsp-replay`, of which
      --kinds takes some; with --mistakes those of `mutant-fuzz`), and each version is built twice, with what the last build
      has kept of the module's commands, and from nothing. Fails for each whose files, messages or exit code are
      others, and not those of a run either that has nothing of them and its linters in the commands' order. Says how many commands ran again, and how long both took. Or the same over the versions that a scenario of `incr-check`
      or `lsp-replay` has, tests/incr-edits and tests/lsp-edits. One that has the line
      `-- commands-check: none is built anew` fails where a build has to begin anew, too. One whose name has the TEXT of --exclude is
      left out. BIN defaults to target/slean-toolchain/bin/lean,
      and what differs is kept below target/commands-check, or --out DIR.
";

struct Setup {
    bin: PathBuf,
    out: PathBuf,
}

/// A file and its versions.
struct Case {
    name: String,
    rel: String,
    flags: Vec<String>,
    lean_path: String,
    /// The modules that it imports, by their names, which are compiled first.
    modules: Vec<(String, String)>,
    /// Of each version: what kind of edit makes it, which one, and its text.
    versions: Vec<[String; 3]>,
    /// Whether it's a project's, all of whose modules are built.
    is_built: bool,
    /// Whether a build of it that has to begin anew counts as wrong: its text says so ([`NEVER_ANEW`]).
    never_anew: bool,
}

/// How often a version is built once more, at most, to find a run that says what the build did that was given its commands: a proof that needs just about as many heartbeats as it may take is found one time
/// and not another. (Such a run has nothing of this text's commands either, but its linters come in the commands' order: [`in_order`].)
const AGAIN: usize = 80;

/// How many seconds a run may take. (A module of Mathlib with a mistake in one of its definitions takes 20 on a machine with nothing else on it, until its limit of heartbeats is met; one that never ends is
/// told from it by the run from nothing, which ends then.)
const LONGEST: u64 = 300;

/// What a run says that was stopped.
const NO_END: &[u8] = b"it doesn't end";

/// What a run wrote and said, and how long it took.
struct Left {
    said: Vec<u8>,
    code: Option<i32>,
    files: BTreeMap<String, Vec<u8>>,
    ms: u128,
}

/// The line of a scenario whose builds give commands back each time: one that begins anew says the same, and takes as long as one from nothing.
const NEVER_ANEW: &str = "-- commands-check: none is built anew";

/// A version of a module, built both ways.
struct Version {
    kind: String,
    edit: String,
    otherwise: Option<String>,
    /// Whether a run that's given nothing of it says just that as well, one time or another ([`AGAIN`]).
    by_chance: bool,
    /// Why the build with the commands ended early, and the module was built once more.
    anew: Option<String>,
    /// How many of its commands ran again, of how many; and why, the first few reasons.
    ran: usize,
    all: usize,
    why: Vec<String>,
    ms: [u128; 2],
}

fn run(
    s: &Setup,
    case: &Case,
    dir: &Path,
    which: &str,
    kept: Option<&Path>,
) -> Result<(Left, String, GoesBy), String> {
    let at = |e: std::io::Error| format!("{}: {e}", dir.display());
    let out = dir.join(which);
    let _ = std::fs::remove_dir_all(&out);
    std::fs::create_dir_all(&out).map_err(at)?;
    let log = dir.join(format!("{which}.log"));
    let _ = std::fs::remove_file(&log);
    let mut c = Command::new(&s.bin);
    c.current_dir(dir.join("src"))
        .args(["-R", "."])
        .args(&case.flags)
        .arg("-o")
        .arg(out.join("m.olean"))
        .arg("-i")
        .arg(out.join("m.ilean"))
        .arg(&case.rel)
        .env("LEAN_PATH", lean_path(case, dir))
        .env_remove("LEAN_SYSROOT")
        .env_remove("SLEAN_DEBUG")
        .env_remove("SLEAN_INTERNAL_COMMANDS")
        // (its addresses are others in each process)
        .env("LEAN_BACKTRACE", "0")
        .env("SLEAN_LOG", format!("incr={}", log.display()))
        .stdin(Stdio::null());
    // (as Lake has it say how far it comes)
    let asked = kept.and_then(|_| Asked::of(&dir.join("asked.olean")));
    if let (Some(kept), Some((name, value))) = (kept, asked.as_ref().and_then(Asked::variable)) {
        c.env("SLEAN_INTERNAL_COMMANDS", kept).env(name, value);
    }
    let begun = Instant::now();
    let ran = run_with_budget(&mut c, Duration::from_secs(LONGEST));
    let (ran, ended) = ran.map_err(|e| format!("{}: {e}", s.bin.display()))?;
    let ms = begun.elapsed().as_millis();
    let mut said = ran.stdout;
    said.extend(ran.stderr);
    if !ended {
        said.extend(NO_END);
    }
    let mut files = BTreeMap::new();
    for e in std::fs::read_dir(&out).map_err(at)?.flatten() {
        files.insert(
            e.file_name().to_string_lossy().into_owned(),
            std::fs::read(e.path()).map_err(at)?,
        );
    }
    let left = Left {
        said,
        code: ran.status.code(),
        files,
        ms,
    };
    let goes_by = asked.map_or(Ok(GoesBy::Nothing), |asked| asked.goes_by());
    let log = std::fs::read_to_string(&log).unwrap_or_default();
    Ok((left, log, goes_by.map_err(at)?))
}

/// The header of a file, its imports and what stands between them.
fn header_of(text: &str) -> &str {
    let mut tokens = lean_text::tokens(text).filter(|t| t.kind != Kind::Doc);
    while let Some(t) = tokens.next() {
        match t.text {
            "module" | "prelude" | "public" | "meta" | "private" => {}
            "import" => {
                tokens.find(|t| !t.is("all"));
            }
            _ => return &text[..t.start],
        }
    }
    text
}

/// What the version `text` of the file leaves, built without anything of its own commands, where the linters come in the order of the commands as in a build that's given some: it's given those of a file that has one
/// other command, which `others` gets the first time. From nothing they come in any order, and some say by that what they say: whoever believes each of those runs doesn't see that a build that's given its commands has
/// lost one linter's part. (Where such a run begins anew, it's one from nothing.)
fn in_order(s: &Setup, case: &Case, dir: &Path, text: &str, others: &Path) -> Result<Left, String> {
    let at = |e: std::io::Error| format!("{}: {e}", dir.display());
    let (file, given) = (
        dir.join("src").join(&case.rel),
        dir.join("others-given.commands"),
    );
    if !others.exists() {
        let other = format!("{}\nexample : 77 = 77 := rfl\n", header_of(text));
        std::fs::write(&file, other).map_err(at)?;
        run(s, case, dir, "others", Some(others))?;
        std::fs::write(&file, text).map_err(at)?;
    }
    std::fs::copy(others, &given).map_err(at)?;
    Ok(match run(s, case, dir, "again", Some(&given))? {
        (left, _, GoesBy::Nothing) => left,
        _ => run(s, case, dir, "again", None)?.0,
    })
}

/// `said` without the name of the function that met a limit of heartbeats, which goes by the threads: of ten builds from nothing one names another.
fn but_for_the_function(said: &[u8]) -> Vec<u8> {
    let said = String::from_utf8_lossy(said);
    let mut parts = said.split("(deterministic) timeout at `");
    let mut out = parts.next().unwrap_or_default().to_string();
    for part in parts {
        out.push_str("(deterministic) timeout");
        out.push_str(part.split_once('`').map_or(part, |(_, rest)| rest));
    }
    out.into_bytes()
}

/// What of `now` is another than in `was`, that of the run from nothing.
fn otherwise(was: &Left, now: &Left) -> Option<String> {
    if was.code != now.code {
        return Some(format!("it ends with {:?} for {:?}", now.code, was.code));
    }
    if but_for_the_function(&was.said) != but_for_the_function(&now.said) {
        let lines = |l: &Left| {
            String::from_utf8_lossy(&l.said)
                .lines()
                .map(str::to_string)
                .collect::<Vec<_>>()
        };
        let (was, now) = (lines(was), lines(now));
        let at = was
            .iter()
            .zip(&now)
            .position(|(a, b)| a != b)
            .unwrap_or(was.len().min(now.len()));
        let line = |all: &[String]| {
            all.get(at)
                .map_or("(nothing)", |l| l)
                .chars()
                .take(200)
                .collect::<String>()
        };
        return Some(format!(
            "it says something else: {} for {}",
            line(&now),
            line(&was)
        ));
    }
    let names = |l: &Left| l.files.keys().cloned().collect::<Vec<_>>();
    if names(was) != names(now) {
        return Some(format!("it writes {:?} for {:?}", names(now), names(was)));
    }
    let others: Vec<&str> = (was.files.iter())
        .filter(|(name, bytes)| now.files[*name] != **bytes)
        .map(|(name, _)| name.as_str())
        .collect();
    (!others.is_empty()).then(|| format!("its {} is another", others.join(" and ")))
}

fn lean_path(case: &Case, dir: &Path) -> String {
    let own = dir.join("lib").display().to_string();
    match case.lean_path.is_empty() {
        true => own,
        false => format!("{own}:{}", case.lean_path),
    }
}

/// The versions of the module `name` of the project `project`.
fn of_module(project: &Path, name: &str, edits: &Edits) -> Result<Vec<[String; 3]>, String> {
    let rel = format!("{}.lean", name.replace('.', "/"));
    let original =
        std::fs::read_to_string(project.join(&rel)).map_err(|e| format!("{rel}: {e}"))?;
    if !edits.mistakes {
        let kinds = crate::edit_replay::kinds_arg(edits.kinds.as_deref())?;
        let all = crate::edit_replay::session(
            &original,
            Path::new(&rel),
            edits.seed,
            edits.count,
            0,
            &kinds,
        );
        return Ok(all
            .into_iter()
            .map(|(kind, edit, text)| [kind.to_string(), edit, text])
            .collect());
    }
    let seed = slean_base::hash::fnv1a(slean_base::hash::FNV1A_OFFSET, rel.as_bytes());
    let mut rng = Random::new(edits.seed ^ seed);
    let mut all = vec![["original".to_string(), String::new(), original.clone()]];
    for _ in 0..edits.count {
        // (each of the text itself: behind most mistakes nothing is right any more)
        let (text, edit) = crate::mutant_fuzz::mutate(&original, &original, &mut rng);
        all.push(["mistake".to_string(), edit, text]);
    }
    Ok(all)
}

/// Which edits are made of a project's modules.
struct Edits {
    count: usize,
    seed: u64,
    kinds: Option<String>,
    mistakes: bool,
}

/// The scenario in the file `path`: what stands behind each of its markers.
fn of_scenario(path: &Path) -> Result<Case, String> {
    let text = std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let name = path
        .file_stem()
        .unwrap_or_default()
        .to_string_lossy()
        .into_owned();
    let of = path
        .parent()
        .and_then(Path::file_name)
        .unwrap_or_default()
        .to_string_lossy();
    let mut case = Case {
        rel: format!("{name}.lean"),
        name: format!("{of}-{name}"),
        flags: Vec::new(),
        lean_path: String::new(),
        modules: Vec::new(),
        versions: Vec::new(),
        is_built: false,
        never_anew: text.lines().any(|line| line == NEVER_ANEW),
    };
    // (a text that begins without a marker is the first version)
    let mut into: Option<bool> = Some(false);
    let mut current = String::new();
    let mut module = String::new();
    let close = |into: Option<bool>, module: &str, text: &mut String, case: &mut Case| {
        let text = std::mem::take(text);
        match into {
            Some(true) => case.modules.push((module.to_string(), text)),
            Some(false) if !(case.versions.is_empty() && text.trim().is_empty()) => {
                let kind = if case.versions.is_empty() {
                    "original"
                } else {
                    "version"
                };
                let number = case.versions.len().to_string();
                case.versions.push([kind.into(), number, text]);
            }
            _ => {}
        }
    };
    for line in text.split_inclusive('\n') {
        let marker = ["-- incr-edits: ", "-- lsp-edits: "]
            .iter()
            .find_map(|m| line.trim_end().strip_prefix(m));
        let Some(marker) = marker else {
            current.push_str(line);
            continue;
        };
        if let Some(args) = marker.strip_prefix("with ") {
            case.flags
                .extend(args.split_whitespace().map(str::to_string));
        } else if let Some(name) = marker.strip_prefix("module ") {
            close(into, &module, &mut current, &mut case);
            (into, module) = (Some(true), name.trim().to_string());
        } else if marker.starts_with("first version") || marker.starts_with("next version") {
            close(into, &module, &mut current, &mut case);
            into = Some(false);
        }
    }
    close(into, &module, &mut current, &mut case);
    Ok(case)
}

fn ask(s: &Setup, case: &Case) -> Result<Vec<Version>, String> {
    let (name, rel) = (&case.name, &case.rel);
    let dir = s.out.join(name);
    let _ = std::fs::remove_dir_all(&dir);
    let at = |e: std::io::Error| format!("{rel}: {e}");
    for (module, text) in &case.modules {
        let source = format!("{}.lean", module.replace('.', "/"));
        let (src, lib) = (dir.join("src").join(&source), dir.join("lib").join(&source));
        for file in [&src, &lib] {
            std::fs::create_dir_all(file.parent().unwrap_or(&dir)).map_err(at)?;
        }
        std::fs::write(&src, text).map_err(at)?;
        let made = Command::new(&s.bin)
            .current_dir(dir.join("src"))
            .args(["-R", ".", "-o"])
            .arg(lib.with_extension("olean"))
            .arg(&source)
            .env("LEAN_PATH", lean_path(case, &dir))
            .stdin(Stdio::null())
            .output()
            .map_err(at)?;
        if !made.status.success() {
            return Err(format!(
                "{source}: {}",
                String::from_utf8_lossy(&made.stdout)
            ));
        }
    }
    let file = dir.join("src").join(rel);
    std::fs::create_dir_all(file.parent().unwrap_or(&dir)).map_err(at)?;
    let (kept, given) = (dir.join("kept.commands"), dir.join("given.commands"));
    let mut out = Vec::new();
    for (i, [kind, edit, text]) in case.versions.iter().enumerate() {
        std::fs::write(&file, text).map_err(at)?;
        let _ = std::fs::remove_file(&given);
        if kept.exists() {
            std::fs::copy(&kept, &given).map_err(at)?;
        }
        // (a build that's given none is one from nothing itself, whose linters come in any order)
        let mut has_order = given.exists();
        let (mut now, mut log, goes_by) = run(s, case, &dir, "given", Some(&given))?;
        let mut anew = None;
        let is_refused = goes_by == GoesBy::Refused;
        if goes_by != GoesBy::Nothing {
            let mut said = log.lines().filter_map(|l| l.split_once("begins anew: "));
            let ended = || format!("{goes_by:?}: it ended with {:?}", now.code);
            anew = Some(said.next().map_or_else(ended, |(_, why)| why.to_string()));
            // (as Lake does)
            let none = slean_pack::made_of::Commands::none();
            std::fs::write(&given, none.to_bytes()).map_err(at)?;
            (now, log, _) = run(s, case, &dir, "given", Some(&given))?;
            has_order = false;
        }
        let (was, ..) = run(s, case, &dir, "nothing", None)?;
        if i == 0 && case.is_built && !was.files.contains_key("m.olean") {
            // (what comes of its edits says nothing then)
            let said = String::from_utf8_lossy(&was.said).into_owned();
            return Err(format!(
                "it isn't built: {}",
                said.lines().next().unwrap_or("")
            ));
        }
        let mut why: BTreeMap<String, usize> = BTreeMap::new();
        for line in log.lines() {
            if let Some((_, reason)) = line.split_once(" runs: ") {
                *why.entry(reason.into()).or_default() += 1;
            }
        }
        let mut reasons: Vec<_> = why.iter().map(|(why, n)| (*n, why.clone())).collect();
        reasons.sort_by_key(|(n, _)| std::cmp::Reverse(*n));
        let all = log.lines().find_map(|l| {
            l.split_once("incr: commands: ")?
                .1
                .split(' ')
                .next()?
                .parse()
                .ok()
        });
        // (a file that's refused from nothing as well has nothing given back that was wrong)
        let otherwise = match is_refused && was.code == Some(0) {
            true => Some("the kernel refuses what a command had left".to_string()),
            false => otherwise(&was, &now),
        };
        let mut by_chance = false;
        // (one that doesn't end isn't asked for again and again)
        let may_be = otherwise.is_some() && !now.said.ends_with(NO_END);
        let others = dir.join(format!("others-{i}.commands"));
        for _ in 0..if may_be { AGAIN } else { 0 } {
            let again = match has_order {
                true => in_order(s, case, &dir, text, &others)?,
                false => run(s, case, &dir, "again", None)?.0,
            };
            by_chance = self::otherwise(&again, &now).is_none();
            if by_chance {
                break;
            }
        }
        if otherwise.is_some() {
            let keep = s.out.join("others").join(format!("{name}-{i}"));
            let _ = std::fs::create_dir_all(&keep);
            let _ = std::fs::write(keep.join("m.lean"), text);
            let _ = std::fs::write(
                keep.join("before.lean"),
                &case.versions[i.saturating_sub(1)][2],
            );
            let _ = std::fs::write(keep.join("given.txt"), &now.said);
            let _ = std::fs::write(keep.join("nothing.txt"), &was.said);
            let _ = std::fs::write(keep.join("log"), &log);
            let _ = std::fs::copy(&kept, keep.join("kept"));
        }
        out.push(Version {
            kind: kind.clone(),
            edit: edit.clone(),
            otherwise,
            by_chance,
            anew,
            ran: why.values().sum(),
            all: all.unwrap_or(0),
            why: reasons
                .into_iter()
                .take(4)
                .map(|(n, why)| format!("{n} {why}"))
                .collect(),
            ms: [now.ms, was.ms],
        });
        // (one that ends with an error keeps what its commands left, too)
        if now.code.is_some() && given.exists() {
            std::fs::rename(&given, &kept).map_err(at)?;
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
    Ok(out)
}

pub fn run_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let valued = [
        "slean",
        "jobs",
        "project",
        "modules",
        "flags",
        "lean-path",
        "edits",
        "seed",
        "kinds",
        "out",
        "exclude",
    ];
    let args = Args::parse(args, &valued)?;
    args.check(&[&valued[..], &["verbose", "mistakes"]].concat())?;
    let root = crate::util::repo_root();
    let bin = args.value("slean").map_or_else(
        || root.join("target/slean-toolchain/bin/lean"),
        PathBuf::from,
    );
    // (each run has a directory of its own)
    let bin = std::path::absolute(&bin).map_err(|e| format!("{}: {e}", bin.display()))?;
    let read = |f: &str| std::fs::read_to_string(f).map_err(|e| format!("{f}: {e}"));
    let number = |name: &str, default: u64| {
        args.value(name).map_or(Ok(default), |n| {
            n.parse().map_err(|e| format!("--{name} {n}: {e}"))
        })
    };
    let edits = Edits {
        count: number("edits", 3)? as usize,
        seed: number("seed", 1)?,
        kinds: args.value("kinds").map(str::to_string),
        mistakes: args.has("mistakes"),
    };
    let mut all: Vec<Case> = Vec::new();
    if let (Some(project), Some(modules)) = (args.value("project"), args.value("modules")) {
        let flags = args
            .value("flags")
            .map(read)
            .transpose()?
            .unwrap_or_default();
        for name in read(modules)?
            .lines()
            .map(str::trim)
            .filter(|l| !l.is_empty())
        {
            all.push(Case {
                name: name.into(),
                rel: format!("{}.lean", name.replace('.', "/")),
                flags: flags.split_whitespace().map(str::to_string).collect(),
                lean_path: args.value("lean-path").unwrap_or("").into(),
                modules: Vec::new(),
                versions: of_module(Path::new(project), name, &edits)?,
                is_built: true,
                never_anew: false,
            });
        }
    }
    for p in &args.positional {
        let mut files = Vec::new();
        match Path::new(p).is_dir() {
            true => crate::util::walk(Path::new(p), &mut files),
            false => files.push(PathBuf::from(p)),
        }
        let is_left_out = |f: &Path| {
            args.value("exclude")
                .is_some_and(|text| f.to_string_lossy().contains(text))
        };
        files.retain(|f| f.extension().is_some_and(|e| e == "lean") && !is_left_out(f));
        files.sort();
        for file in files {
            all.push(of_scenario(&file)?);
        }
    }
    if all.is_empty() {
        return Err(format!("usage:\n{USAGE}"));
    }
    let out = args
        .value("out")
        .map_or_else(|| root.join("target/commands-check"), PathBuf::from);
    let setup = Setup {
        bin,
        out: std::path::absolute(&out).map_err(|e| format!("{}: {e}", out.display()))?,
    };
    let _ = std::fs::remove_dir_all(&setup.out);
    let jobs = crate::util::jobs(&args, 1024 * slean_oracle::room::MIB);
    let results = par_map(&all, jobs, |case| ask(&setup, case));
    let (mut wrong, mut anew) = (0, 0);
    // By kind of edit: how many, commands that ran, all, and both times.
    let mut kinds: BTreeMap<&str, [u128; 5]> = BTreeMap::new();
    for (case, versions) in all.iter().zip(&results) {
        let name = &case.name;
        let versions = match versions {
            Ok(versions) => versions,
            Err(e) => {
                println!("{name}: {e}");
                wrong += 1;
                continue;
            }
        };
        for v in versions {
            let its = kinds.entry(&v.kind).or_default();
            for (sum, more) in
                its.iter_mut()
                    .zip([1, v.ran as u128, v.all as u128, v.ms[0], v.ms[1]])
            {
                *sum += more;
            }
            if let Some(why) = &v.anew {
                anew += 1;
                wrong += usize::from(case.never_anew);
                println!("{name}: built anew behind {}: {}: {why}", v.kind, v.edit);
            }
            if let Some(why) = &v.otherwise {
                let how = match v.by_chance {
                    true => "by chance, as another build without them",
                    false => "OTHERWISE",
                };
                wrong += usize::from(!v.by_chance);
                println!("{name}: {how} behind {}: {}: {why}", v.kind, v.edit);
            } else if args.has("verbose") {
                let why = v.why.join("; ").chars().take(300).collect::<String>();
                println!(
                    "{name}: {}: {}: {} of {} ran, {} ms for {}: {why}",
                    v.kind, v.edit, v.ran, v.all, v.ms[0], v.ms[1]
                );
            }
        }
    }
    for (kind, [count, ran, all, with, without]) in kinds {
        println!(
            "  {kind:12} {count:5}: {ran:7} of {all:7} commands ran, {:7.1} s for {:7.1}",
            with as f64 / 1000.0,
            without as f64 / 1000.0
        );
    }
    println!("  {anew} were built anew");
    match wrong {
        0 => Ok(()),
        n => Err(format!("commands-check: {n} answers are others")),
    }
}

#[cfg(test)]
mod tests {
    use super::but_for_the_function;

    /// spec 043 FR39: two builds that say the same but for the function in which a limit of heartbeats was met say the same.
    #[test]
    fn the_function_that_met_a_limit_goes_by_the_threads() {
        let said = |f: &str| {
            format!("a.lean:1:2: error: (deterministic) timeout at `{f}`, maximum number of heartbeats (200000) has been reached\nb `x`\n").into_bytes()
        };
        assert_eq!(
            but_for_the_function(&said("whnf")),
            but_for_the_function(&said("isDefEq"))
        );
        assert_eq!(but_for_the_function(b"a `x`\n"), b"a `x`\n");
        assert_ne!(
            but_for_the_function(&said("whnf")),
            but_for_the_function(b"b `x`\n")
        );
    }
}
