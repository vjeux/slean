//! `cargo xtask journal-check`: spec 043 FR41 asked of any Lean files, and of a project's modules: what each command did to the environment, done again without the
//! command, leaves what the command left; and a module's file that's written of nothing but such steps is the one that a plain run writes, byte for byte.
use crate::util::{Args, par_map, walk};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

pub const USAGE: &str = "  journal-check [--slean BIN] [--jobs N] [--verbose] [--project DIR --modules FILE [--flags FILE] --lean-path PATH]
                [--exclude TEXT] [<file or dir>...]
      spec 043 FR41 over Lean files (every `.lean` file below a directory), or over the modules of a project that FILE names, a
      dotted name on a line, compiled from DIR with the flags of --flags FILE and that LEAN_PATH. Each is run three times:
      with every command's steps done again beside it, compared with what it left; as a build runs it; and with its files written
      of the environment that all steps together make. Says how many commands left the same, how many can't be done again, by
      why, and fails for each that leaves something else, and for each module whose files, messages or exit code are others.
      A file whose name has the TEXT of --exclude is left out.
      BIN defaults to target/slean-toolchain/bin/lean.
";

struct One {
    name: String,
    /// Where it's compiled from, and its file there.
    dir: PathBuf,
    file: PathBuf,
    /// Whether it's a project's, all of whose modules are built.
    is_built: bool,
}

struct Setup {
    bin: PathBuf,
    flags: Vec<String>,
    lean_path: Option<String>,
    out: PathBuf,
}

/// What a run wrote and said.
#[derive(PartialEq, Eq)]
struct Left {
    said: Vec<u8>,
    code: Option<i32>,
    files: BTreeMap<String, Vec<u8>>,
}

#[derive(Default)]
struct Found {
    same: usize,
    lost: Vec<(u64, String)>,
    other: Vec<(u64, String)>,
    /// Whether a plain run wrote the module's file.
    written: bool,
    /// What's another in the files that are made of the steps alone.
    files: Option<String>,
    /// A run that didn't get to its end.
    failed: Option<String>,
}

fn run(s: &Setup, one: &One, debug: Option<&str>, log: Option<&Path>) -> Result<Left, String> {
    let which = debug.unwrap_or("plain");
    let dir = s.out.join(&one.name).join(which);
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let mut c = Command::new(&s.bin);
    c.current_dir(&one.dir)
        .args(["-R", "."])
        .args(&s.flags)
        .arg("-o")
        .arg(dir.join("m.olean"))
        .arg("-i")
        .arg(dir.join("m.ilean"))
        .arg(&one.file)
        .env_remove("LEAN_SYSROOT")
        .env_remove("SLEAN_DEBUG")
        .env_remove("SLEAN_LOG")
        .stdin(Stdio::null());
    if let Some(path) = &s.lean_path {
        c.env("LEAN_PATH", path);
    }
    if let Some(debug) = debug {
        c.env("SLEAN_DEBUG", debug);
    }
    if let Some(log) = log {
        c.env("SLEAN_LOG", format!("incr={}", log.display()));
    }
    let out = c
        .output()
        .map_err(|e| format!("{}: {e}", s.bin.display()))?;
    let mut said = out.stdout;
    said.extend(out.stderr);
    let mut files = BTreeMap::new();
    for e in std::fs::read_dir(&dir)
        .map_err(|e| e.to_string())?
        .flatten()
    {
        let bytes = std::fs::read(e.path()).map_err(|e| e.to_string())?;
        files.insert(e.file_name().to_string_lossy().into_owned(), bytes);
    }
    let _ = std::fs::remove_dir_all(&dir);
    Ok(Left {
        said,
        code: out.status.code(),
        files,
    })
}

/// What of `now` is another than in `was`, the plain run's.
fn otherwise(was: &Left, now: &Left) -> Option<String> {
    if was.code != now.code {
        return Some(format!("it ends with {:?} for {:?}", now.code, was.code));
    }
    if was.said != now.said {
        return Some("it says something else".into());
    }
    let names = |l: &Left| l.files.keys().cloned().collect::<Vec<_>>();
    if names(was) != names(now) {
        return Some(format!("it writes {:?} for {:?}", names(now), names(was)));
    }
    let differs = was
        .files
        .iter()
        .find(|(name, bytes)| now.files[*name] != **bytes);
    differs.map(|(name, bytes)| {
        let now = &now.files[name];
        let at = bytes.iter().zip(now).position(|(a, b)| a != b);
        let at = at.unwrap_or(bytes.len().min(now.len()));
        format!(
            "its {name} is another from byte {at} on ({} bytes for {})",
            now.len(),
            bytes.len()
        )
    })
}

fn ask(s: &Setup, one: &One) -> Result<Found, String> {
    let mut found = Found::default();
    let log = s.out.join(format!("{}.log", one.name));
    let _ = std::fs::remove_file(&log);
    let plain = run(s, one, None, None)?;
    found.written = plain.files.contains_key("m.olean");
    let beside = run(s, one, Some("journal"), Some(&log))?;
    if beside.code != plain.code {
        found.failed = Some(format!(
            "beside itself it ends with {:?} for {:?}",
            beside.code, plain.code
        ));
    }
    for line in std::fs::read_to_string(&log).unwrap_or_default().lines() {
        let Some(rest) = line.split_once("incr: journal ").map(|(_, rest)| rest) else {
            continue;
        };
        let (at, said) = rest.split_once(' ').unwrap_or((rest, ""));
        let at = at.parse().unwrap_or(0);
        if said == "same" {
            found.same += 1;
        } else if let Some(why) = said.strip_prefix("lost: ") {
            found.lost.push((at, why.into()));
        } else {
            found
                .other
                .push((at, said.trim_start_matches("other: ").into()));
        }
    }
    let _ = std::fs::remove_file(&log);
    let of_steps = run(s, one, Some("journal-file"), None)?;
    found.files = otherwise(&plain, &of_steps);
    let _ = std::fs::remove_dir_all(s.out.join(&one.name));
    Ok(found)
}

pub fn run_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let valued = [
        "slean",
        "jobs",
        "project",
        "modules",
        "flags",
        "lean-path",
        "exclude",
    ];
    let args = Args::parse(args, &valued)?;
    args.check(&[&valued[..], &["verbose"]].concat())?;
    let root = crate::util::repo_root();
    let bin = args.value("slean").map_or_else(
        || root.join("target/slean-toolchain/bin/lean"),
        PathBuf::from,
    );
    // (each run has a directory of its own)
    let bin = std::path::absolute(&bin).map_err(|e| format!("{}: {e}", bin.display()))?;
    let read = |f: &str| std::fs::read_to_string(f).map_err(|e| format!("{f}: {e}"));
    let mut all = Vec::new();
    for p in &args.positional {
        let mut files = Vec::new();
        match Path::new(p).is_dir() {
            true => walk(Path::new(p), &mut files),
            false => files.push(PathBuf::from(p)),
        }
        let is_left_out = |f: &Path| {
            args.value("exclude")
                .is_some_and(|text| f.to_string_lossy().contains(text))
        };
        files.retain(|f| f.extension().is_some_and(|e| e == "lean") && !is_left_out(f));
        files.sort();
        for file in files {
            let file =
                std::fs::canonicalize(&file).map_err(|e| format!("{}: {e}", file.display()))?;
            let name = file.with_extension("").to_string_lossy().replace('/', ".");
            all.push(One {
                name: name.trim_start_matches('.').into(),
                dir: file
                    .parent()
                    .map_or_else(|| root.clone(), Path::to_path_buf),
                file: PathBuf::from(file.file_name().unwrap_or_default()),
                is_built: false,
            });
        }
    }
    let project = args
        .value("project")
        .map_or_else(|| root.clone(), PathBuf::from);
    if let Some(modules) = args.value("modules") {
        for name in read(modules)?
            .lines()
            .map(str::trim)
            .filter(|l| !l.is_empty())
        {
            let file = PathBuf::from(format!("{}.lean", name.replace('.', "/")));
            all.push(One {
                name: name.into(),
                dir: project.clone(),
                file,
                is_built: true,
            });
        }
    }
    if all.is_empty() {
        return Err(format!("usage:\n{USAGE}"));
    }
    let flags = match args.value("flags") {
        Some(f) => read(f)?.split_whitespace().map(str::to_string).collect(),
        None => Vec::new(),
    };
    let setup = Setup {
        bin,
        flags,
        lean_path: args.value("lean-path").map(str::to_string),
        out: root.join("target/journal-check"),
    };
    let jobs = crate::util::jobs(&args, 1024 * slean_oracle::room::MIB);
    let results = par_map(&all, jobs, |one| ask(&setup, one));
    let (mut same, mut wrong) = (0, 0);
    let mut lost: BTreeMap<String, usize> = BTreeMap::new();
    let (mut files, mut unwritten) = (0, 0);
    for (one, found) in all.iter().zip(results) {
        let found = match found {
            Ok(found) => found,
            Err(e) => {
                println!("{}: {e}", one.name);
                wrong += 1;
                continue;
            }
        };
        // (a project's module that isn't built from its own text says nothing of what's asked here)
        if one.is_built && !found.written {
            println!("{}: it isn't built", one.name);
            wrong += 1;
        }
        same += found.same;
        for (at, why) in &found.lost {
            *lost.entry(why.clone()).or_default() += 1;
            if args.has("verbose") {
                println!("{} at byte {at}: can't be done again: {why}", one.name);
            }
        }
        for (at, why) in &found.other {
            wrong += 1;
            println!(
                "{} at byte {at}: OTHERWISE: {}",
                one.name,
                why.chars().take(600).collect::<String>()
            );
        }
        if let Some(why) = &found.failed {
            wrong += 1;
            println!("{}: OTHERWISE: {why}", one.name);
        }
        match &found.files {
            None if !found.written => unwritten += 1,
            None => files += 1,
            Some(why) if found.lost.is_empty() => {
                wrong += 1;
                println!("{}: OTHERWISE, made of the steps alone: {why}", one.name);
            }
            Some(why) if args.has("verbose") => {
                println!("{}: made of the steps alone: {why}", one.name);
            }
            Some(_) => {}
        }
    }
    let gone: usize = lost.values().sum();
    println!(
        "{} files: the .olean of {files} is the same, made of the steps alone, and {unwritten} write none and say the same; {} commands, {same} of them leave the same done again, {gone} can't be done again",
        all.len(),
        same + gone,
    );
    let mut lost: Vec<_> = lost.into_iter().collect();
    lost.sort_by_key(|(_, n)| std::cmp::Reverse(*n));
    for (why, n) in lost {
        println!("  {n:6}  {why}");
    }
    match wrong {
        0 => Ok(()),
        n => Err(format!("journal-check: {n} answers are others")),
    }
}
