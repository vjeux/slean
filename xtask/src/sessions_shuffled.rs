//! `cargo xtask sessions-shuffled` (spec 044 FR15): every module of a built Lake project compiled
//! again, once in a fresh `lean` process each and once as sessions of one long-lived
//! `lean --lake-worker` process running several at a time, in seeded shuffled orders; every exit
//! code, message and reproducible artifact must be byte-identical between the two.
//!
//! The modules and their command lines come from the project's build traces: Lake logs each
//! module's `lean` command line (`.> ENV=… lean <file> -o … --setup … --json`) in the module's
//! trace (its `.trace` file, or the record its pack holds: spec 031 FR117). Every module's imports are built already, so any order is a valid one. Each
//! run writes its artifacts (`-o`, `-i`, `-c`) under a directory of its own, with `SLEAN_PACK=0`
//! (a `.slean` file is not reproducible from one fresh run to the next) and an empty cache
//! directory of its own (the proof-term cache a run fills changes what a later one writes).

use slean_base::part::Part;
use slean_oracle::room::{AtOnce, MIB};
use slean_oracle::toolchain::users_command;
use std::collections::{BTreeMap, HashMap, VecDeque};
use std::io::{BufRead, BufReader, Read, Write};
use std::path::{Path, PathBuf};
use std::process::Stdio;

pub const USAGE: &str =
    "  sessions-shuffled <project> [--seed N]... [--at-once N] [--jobs N] [--lean BIN]
                    [--work DIR] [--filter S] [--budget-mib N]
      spec 044 FR15: compiles every module of the built Lake project <project> again (its
      modules' build traces hold their command lines): in a fresh `lean` process each (--jobs
      at once, default the CPUs), then as sessions of one `lean --lake-worker` process running
      --at-once of them at a time (default 8), in the order each --seed shuffles (default 1 and
      2); a worker past --budget-mib (default 65536) is replaced. Exit codes, standard output
      and error, and the artifacts (`SLEAN_PACK=0`: .olean, .olean.private, .olean.server,
      .ir, .ir.sig, .ilean, .c) must be byte-identical; fails listing each difference. --lean
      defaults to the `lean` of the traces' command lines; --filter keeps the modules whose
      source path contains S; the runs go under --work (default target/sessions-shuffled).
";

/// Where a session's output is another than a fresh process's: the first such line of each, its start.
fn apart(fresh: &[u8], session: &[u8]) -> String {
    let [fresh, session] = [fresh, session].map(String::from_utf8_lossy);
    let (mut fresh, mut session) = (fresh.lines(), session.lines());
    loop {
        let (f, s) = (fresh.next(), session.next());
        if f != s || f.is_none() {
            let start =
                |l: Option<&str>| l.map_or("nothing".into(), |l| l.chars().take(800).collect());
            let [f, s]: [String; 2] = [f, s].map(start);
            return format!("{s}\n    in a fresh process: {f}");
        }
    }
}

/// A module's compile, as its build trace logged it.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Compile {
    /// The environment the command line set (`LEAN_PATH`, …).
    env: Vec<(String, String)>,
    /// The `lean` it ran.
    lean: String,
    /// Its arguments, in their order (options a package's `moreLeanArgs` adds, `-D…`, come before
    /// the source file).
    args: Vec<String>,
    /// The source file among them.
    source: String,
}

/// The compile a trace's log line `message` records (`.> ENV=… lean <file> … --setup …`).
fn parse_command_line(message: &str) -> Option<Compile> {
    let rest = message.strip_prefix(".> ")?;
    let mut words = rest.split_whitespace().peekable();
    let mut env = Vec::new();
    while let Some(w) = words.peek() {
        match w.split_once('=') {
            Some((k, v)) if !k.is_empty() && !k.starts_with('-') && !k.contains('/') => {
                env.push((k.to_string(), v.to_string()));
                words.next();
            }
            _ => break,
        }
    }
    let lean = words.next()?.to_string();
    let args: Vec<String> = words.map(String::from).collect();
    if !args.iter().any(|a| a == "--setup") {
        return None;
    }
    let source = args
        .iter()
        .find(|a| !a.starts_with('-') && a.ends_with(".lean"))?
        .clone();
    Some(Compile {
        env,
        lean,
        args,
        source,
    })
}

/// The module compiles the traces under `project` record: its own and its packages' builds.
fn compiles(project: &Path) -> Result<Vec<Compile>, String> {
    let mut libs = vec![project.join(".lake/build/lib/lean")];
    if let Ok(rd) = std::fs::read_dir(project.join(".lake/packages")) {
        for e in rd.flatten() {
            libs.push(e.path().join(".lake/build/lib/lean"));
        }
    }
    let mut texts = std::collections::BTreeMap::new();
    for lib in &libs {
        let mut traces = Vec::new();
        collect_traces(lib, &mut traces);
        for t in traces {
            let text = std::fs::read_to_string(&t).map_err(|e| format!("{}: {e}", t.display()))?;
            texts.insert(t, text);
        }
        // spec 031 FR117: a native build keeps its modules' traces in their packs.
        for (t, r) in slean_pack::lake_traces::records_under(lib) {
            if t.extension().is_some_and(|x| x == "trace") {
                texts.insert(t, String::from_utf8_lossy(&r.data).into_owned());
            }
        }
    }
    let mut out = Vec::new();
    for text in texts.into_values() {
        let Ok(json) = serde_json::from_str::<serde_json::Value>(&text) else {
            continue;
        };
        let log = json.get("log").and_then(|l| l.as_array());
        let compile = log.into_iter().flatten().find_map(|entry| {
            entry
                .get("message")
                .and_then(|m| m.as_str())
                .and_then(parse_command_line)
        });
        if let Some(c) = compile {
            out.push(c);
        }
    }
    Ok(out)
}

fn collect_traces(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(rd) = std::fs::read_dir(dir) else {
        return;
    };
    for e in rd.flatten() {
        let p = e.path();
        if p.is_dir() {
            collect_traces(&p, out);
        } else if p.extension().is_some_and(|x| x == "trace") {
            out.push(p);
        }
    }
}

/// `args` with the artifacts it writes (`-o`, `-i`, `-c`) moved from under `project` to under
/// `out`.
fn redirect(args: &[String], project: &Path, out: &Path) -> Vec<String> {
    let mut v = Vec::with_capacity(args.len());
    let mut next_is_output = false;
    for a in args {
        if next_is_output {
            let p = Path::new(a);
            let rel = p.strip_prefix(project).unwrap_or(p);
            let rel = rel.strip_prefix("/").unwrap_or(rel);
            v.push(out.join(rel).to_string_lossy().into_owned());
            next_is_output = false;
        } else {
            next_is_output = matches!(a.as_str(), "-o" | "-i" | "-c");
            v.push(a.clone());
        }
    }
    v
}

/// `0..n` in the order that `seed` makes of it.
fn shuffled(n: usize, seed: u64) -> Vec<usize> {
    let mut v: Vec<usize> = (0..n).collect();
    slean_base::random::Random::new(seed).shuffle(&mut v);
    v
}

/// What one compile gave: its exit code and its outputs, the run's own directory replaced by
/// `<out>` in them.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Outcome {
    exit: i64,
    stdout: Vec<u8>,
    stderr: Vec<u8>,
}

fn normalized(bytes: &[u8], dir: &Path) -> Vec<u8> {
    let needle = dir.to_string_lossy();
    let text = String::from_utf8_lossy(bytes);
    text.replace(needle.as_ref(), "<out>").into_bytes()
}

/// The answers a worker wrote on `r` (`{"id": …, "exit": …, "stdout": n, "stderr": m}` and the
/// outputs' bytes after it, or `{"id": …, "declined": why}`), by request id; read until the
/// stream ends.
pub(crate) fn read_answers(r: impl Read) -> HashMap<u64, Result<(i64, Vec<u8>, Vec<u8>), String>> {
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

/// The files under `dir`, by path relative to it.
fn files_under(dir: &Path) -> BTreeMap<PathBuf, PathBuf> {
    fn walk(base: &Path, d: &Path, out: &mut BTreeMap<PathBuf, PathBuf>) {
        let Ok(rd) = std::fs::read_dir(d) else {
            return;
        };
        for e in rd.flatten() {
            let p = e.path();
            if p.is_dir() {
                walk(base, &p, out);
            } else if let Ok(rel) = p.strip_prefix(base) {
                out.insert(rel.to_path_buf(), p.clone());
            }
        }
    }
    let mut out = BTreeMap::new();
    walk(dir, dir, &mut out);
    out
}

/// The differences between the artifacts under `a` and under `b`, by file (`.slean` files left out: not
/// reproducible between two fresh runs).
fn artifact_differences(a: &Path, b: &Path) -> Vec<(PathBuf, &'static str)> {
    let (fa, fb) = (files_under(a), files_under(b));
    let mut diffs = Vec::new();
    let keep = |p: &Path| p.extension().is_none_or(|x| x != "slean");
    for (rel, pa) in fa.iter().filter(|(r, _)| keep(r)) {
        match fb.get(rel) {
            None => diffs.push((rel.clone(), "only in the fresh run")),
            Some(pb) => {
                if std::fs::read(pa).ok() != std::fs::read(pb).ok() {
                    diffs.push((rel.clone(), "differs"));
                }
            }
        }
    }
    for rel in fb.keys().filter(|r| keep(r)) {
        if !fa.contains_key(rel) {
            diffs.push((rel.clone(), "only in the sessions' run"));
        }
    }
    diffs
}

struct Args {
    project: PathBuf,
    seeds: Vec<u64>,
    at_once: usize,
    jobs: Option<usize>,
    lean: Option<String>,
    work: PathBuf,
    filter: Vec<String>,
    budget_mib: u64,
}

fn parse_args(args: impl Iterator<Item = String>) -> Result<Args, String> {
    let mut a = Args {
        project: PathBuf::new(),
        seeds: Vec::new(),
        at_once: 8,
        jobs: None,
        lean: None,
        work: PathBuf::from("target/sessions-shuffled"),
        filter: Vec::new(),
        budget_mib: 65536,
    };
    let mut args = args.peekable();
    let mut project = None;
    fn value(args: &mut impl Iterator<Item = String>, name: &str) -> Result<String, String> {
        args.next().ok_or(format!("{name} needs a value"))
    }
    while let Some(x) = args.next() {
        let args = &mut args;
        match x.as_str() {
            "--seed" => a.seeds.push(
                value(args, "--seed")?
                    .parse()
                    .map_err(|e| format!("--seed: {e}"))?,
            ),
            "--at-once" => {
                a.at_once = value(args, "--at-once")?
                    .parse()
                    .map_err(|e| format!("--at-once: {e}"))?
            }
            "--jobs" => {
                let jobs = value(args, "--jobs")?.parse();
                a.jobs = Some(jobs.map_err(|e| format!("--jobs: {e}"))?);
            }
            "--lean" => a.lean = Some(value(args, "--lean")?),
            "--work" => a.work = PathBuf::from(value(args, "--work")?),
            "--filter" => a.filter.push(value(args, "--filter")?),
            "--budget-mib" => {
                a.budget_mib = value(args, "--budget-mib")?
                    .parse()
                    .map_err(|e| format!("--budget-mib: {e}"))?
            }
            p if !p.starts_with('-') && project.is_none() => project = Some(PathBuf::from(p)),
            other => {
                return Err(format!(
                    "sessions-shuffled: unknown argument {other}\n{USAGE}"
                ));
            }
        }
    }
    a.project =
        std::fs::canonicalize(project.ok_or(format!("sessions-shuffled: a project\n{USAGE}"))?)
            .map_err(|e| format!("the project: {e}"))?;
    if a.seeds.is_empty() {
        a.seeds = vec![1, 2];
    }
    a.at_once = a.at_once.max(1);
    Ok(a)
}

/// The environment of a run: the compile's own, `SLEAN_PACK=0`, the run's cache directory, and a `PATH` that has the toolchain's `lean`
/// before all others, as in a build by its `lake` (Lean's Process.lean runs `lean` by its name).
fn run_env(lean: &str, c: &Compile, cache: &Path) -> Vec<(String, String)> {
    let mut env = c.env.clone();
    env.push(("SLEAN_PACK".into(), "0".into()));
    let bin = Path::new(lean).parent().unwrap_or(Path::new(""));
    let path = std::env::var_os("PATH").unwrap_or_default();
    let path = std::iter::once(bin.to_path_buf()).chain(std::env::split_paths(&path));
    if let Ok(path) = std::env::join_paths(path) {
        env.push(("PATH".into(), path.to_string_lossy().into_owned()));
    }
    // a panic's backtrace names the addresses of its process's frames, which no two processes
    // share (stock Lean's as well): the panic's message alone is compared, unless asked otherwise
    if std::env::var_os("LEAN_BACKTRACE").is_none() {
        env.push(("LEAN_BACKTRACE".into(), "0".into()));
    }
    env.push((
        "XDG_CACHE_HOME".into(),
        cache.to_string_lossy().into_owned(),
    ));
    env
}

/// A run's own empty cache directory, beside its artifacts' (`<out>.cache`).
fn cache_dir(out: &Path) -> Result<PathBuf, String> {
    let mut name = out.as_os_str().to_owned();
    name.push(".cache");
    let cache = PathBuf::from(name);
    fresh_dir(&cache)?;
    Ok(cache)
}

fn fresh_dir(p: &Path) -> Result<(), String> {
    let _ = std::fs::remove_dir_all(p);
    std::fs::create_dir_all(p).map_err(|e| format!("{}: {e}", p.display()))
}

/// The output directories `args` names, created.
fn make_parents(args: &[String]) {
    let mut next = false;
    for a in args {
        if next {
            if let Some(d) = Path::new(a).parent() {
                let _ = std::fs::create_dir_all(d);
            }
        }
        next = matches!(a.as_str(), "-o" | "-i" | "-c");
    }
}

/// Each compile in a fresh `lean` process, `jobs` at a time, its artifacts under `out`.
fn fresh_run(a: &Args, lean: &str, cs: &[Compile], out: &Path) -> Result<Vec<Outcome>, String> {
    fresh_dir(out)?;
    let cache = cache_dir(out)?;
    let next = std::sync::Mutex::new(0usize);
    let results = std::sync::Mutex::new(vec![None; cs.len()]);
    // (3,297 modules, 176 at once: 70 GiB)
    let room = AtOnce::of(a.jobs, 448 * MIB).now(cs.len());
    slean_base::sync::scope(|s| {
        for _ in 0..room.at_once {
            s.spawn(|| {
                loop {
                    let i = {
                        let mut n = next.lock().unwrap_or_else(|e| e.into_inner());
                        let i = *n;
                        *n += 1;
                        i
                    };
                    let Some(c) = cs.get(i) else {
                        return;
                    };
                    let outcome = run_alone(a, lean, c, out, &cache);
                    results.lock().unwrap_or_else(|e| e.into_inner())[i] = Some(outcome);
                }
            });
        }
    });
    let results = results.into_inner().unwrap_or_else(|e| e.into_inner());
    let ran = results.into_iter().map(|o| o.expect("every compile ran"));
    // (One that failed beside the others is run once more by itself. Some of Lean's tests go by the clock, as `bv_decide`'s SAT solver
    // does, and a machine whose processors are all busy is too slow for them.)
    let once_more = |(o, c): (Outcome, &Compile)| {
        if o.exit == 0 {
            return o;
        }
        let again = run_alone(a, lean, c, out, &cache);
        println!(
            "  {}: exit {} beside the others, {} by itself; what it said beside them: {}",
            c.source,
            o.exit,
            again.exit,
            slean_oracle::slean::truncate(&String::from_utf8_lossy(&o.stdout), 400)
        );
        again
    };
    Ok(ran.zip(cs).map(once_more).collect())
}

/// The compile `c` in a `lean` of its own, what it writes under `out`.
fn run_alone(a: &Args, lean: &str, c: &Compile, out: &Path, cache: &Path) -> Outcome {
    let args = redirect(&c.args, &a.project, out);
    make_parents(&args);
    let o = users_command(lean)
        .args(&args)
        .envs(run_env(lean, c, cache))
        .current_dir(&a.project)
        .stdin(Stdio::null())
        .output();
    match o {
        Ok(o) => Outcome {
            exit: o.status.code().map_or(-1, i64::from),
            stdout: normalized(&o.stdout, out),
            stderr: normalized(&o.stderr, out),
        },
        Err(e) => Outcome {
            exit: -1,
            stdout: Vec::new(),
            stderr: e.to_string().into_bytes(),
        },
    }
}

/// The `.olean` files that the compile `c` writes, where the project has them.
fn oleans(c: &Compile, project: &Path) -> Vec<(Part, PathBuf)> {
    let o = c.args.iter().skip_while(|a| *a != "-o").nth(1);
    let Some(olean) = o.map(Path::new) else {
        return vec![];
    };
    let olean = olean.strip_prefix(project).unwrap_or(olean);
    let part = |part: Part| (part, part.beside(olean));
    Part::DATA.map(part).into()
}

/// How often a module is compiled in fresh processes to see whether it comes out in more than one way.
const AGAIN: usize = 24;

/// How many modules of a run may come out otherwise by themselves. (One of Lean 4.37.0's tests does, none of 4.36.0's.)
const VARY: usize = 4;

/// spec 044 FR15: the module of `cs[i]` came out in its session, which wrote under `session`, with other `.olean` files than in the fresh
/// process that wrote under `fresh`, and with nothing else other. An error unless that's no matter of the session: fresh processes write
/// it in more than one way among themselves, as one thread or another comes first; the session's is the same module but for the
/// proofs of theorems and what's numbered; and where each command waits for the one before it, which leaves one way, a session among
/// others writes a fresh process's bytes.
fn varies_by_itself(
    a: &Args,
    lean: &str,
    (cs, i): (&[Compile], usize),
    (fresh, session): (&Path, &Path),
    work: &Path,
) -> Result<(), String> {
    let files = oleans(&cs[i], &a.project);
    let there = |out: &Path| -> Vec<(Part, PathBuf)> {
        let at = files.iter().map(|(part, f)| (*part, out.join(f)));
        at.filter(|(_, f)| f.is_file()).collect()
    };
    let bytes = |out: &Path| -> Vec<_> {
        files
            .iter()
            .map(|(_, f)| std::fs::read(out.join(f)).ok())
            .collect()
    };
    let first = bytes(fresh);
    let once = |n: usize| {
        let out = work.join(format!("again-{n}"));
        let ran = fresh_dir(&out)
            .and_then(|()| cache_dir(&out))
            .map(|cache| run_alone(a, lean, &cs[i], &out, &cache));
        ran.map(|_| bytes(&out) != first)
    };
    let mut other = false;
    for round in 0..AGAIN / 8 {
        let these: Result<Vec<bool>, String> = std::thread::scope(|s| {
            let all: Vec<_> = (0..8)
                .map(|n| s.spawn(move || once(8 * round + n)))
                .collect();
            all.into_iter().map(|t| t.join().unwrap()).collect()
        });
        other = these?.contains(&true);
        if other {
            break;
        }
    }
    if !other {
        return Err(format!("{AGAIN} fresh processes write it in one way"));
    }
    slean_oracle::olean_store::equivalent_parts(&there(fresh), &there(session))?;
    let mut few = cs[i.saturating_sub(a.at_once)..(i + a.at_once).min(cs.len())].to_vec();
    let own = i.min(a.at_once);
    few[own].args.insert(0, "-DElab.async=false".into());
    let (alone, among) = (work.join("in-turn-alone"), work.join("in-turn-among"));
    fresh_dir(&alone)?;
    let was = run_alone(a, lean, &few[own], &alone, &cache_dir(&alone)?);
    let is = sessions_run(a, lean, &few, &shuffled(few.len(), 1), &among)?.swap_remove(own);
    let apart = artifact_differences(&alone, &among);
    let apart = apart
        .iter()
        .find(|(_, how)| !how.starts_with("only in the sessions'"));
    match apart {
        Some((f, how)) => Err(format!(
            "where each command waits for the one before it, too: {}: {how}",
            f.display()
        )),
        None if was != is => {
            Err("where each command waits for the one before it, it says something else".into())
        }
        None => Ok(()),
    }
}

/// What a worker says of a module that leaves its process, having changed nothing (spec 044 FR48).
const LEAVES: &str = "it needs a process of its own";

/// Each compile as a session of `lean --lake-worker` processes running `at_once` at a time, in
/// the order `order` gives; a request a worker declines (it retires past its budget) goes to the
/// next worker. One that leaves ([`LEAVES`]) starts over in a process of its own, as in a `lake build`; they are to
/// be few. Errors name the compiles no worker ran.
fn sessions_run(
    a: &Args,
    lean: &str,
    cs: &[Compile],
    order: &[usize],
    out: &Path,
) -> Result<Vec<Outcome>, String> {
    fresh_dir(out)?;
    let cache = cache_dir(out)?;
    let env = run_env(lean, &cs[0], &cache);
    let mut results: Vec<Option<Outcome>> = vec![None; cs.len()];
    let mut pending: VecDeque<usize> = order.iter().copied().collect();
    let mut declined_why = HashMap::new();
    let mut alone: Vec<usize> = Vec::new();
    for _worker in 0..64 {
        if pending.is_empty() {
            break;
        }
        // the trace's tuning, then the caller's (`SLEAN_TUNE=session-bases=N`: spec 044 FR17's
        // bases)
        let tune: Vec<String> = env
            .iter()
            .filter(|(k, _)| k == "SLEAN_TUNE")
            .map(|(_, v)| v.clone())
            .chain(std::env::var("SLEAN_TUNE").ok().filter(|v| !v.is_empty()))
            .collect();
        let mut child = users_command(lean)
            .arg("--lake-worker")
            .arg(a.budget_mib.to_string())
            .arg(a.at_once.to_string())
            .envs(env.iter().cloned())
            .env("SLEAN_TUNE", tune.join(","))
            .current_dir(&a.project)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit())
            .spawn()
            .map_err(|e| format!("{lean} --lake-worker: {e}"))?;
        let mut stdin = child.stdin.take().ok_or("the worker's input")?;
        let mut stdout = BufReader::new(child.stdout.take().ok_or("the worker's output")?);
        let mut ready = String::new();
        if stdout.read_line(&mut ready).map_err(|e| e.to_string())? == 0
            || ready.trim_end() != "ready"
        {
            let _ = child.kill();
            let _ = child.wait();
            return Err(format!("the worker did not start: {ready:?}"));
        }
        let batch: Vec<usize> = pending.drain(..).collect();
        let reqs: Vec<String> = batch
            .iter()
            .map(|&i| {
                let args = redirect(&cs[i].args, &a.project, out);
                make_parents(&args);
                serde_json::json!({
                    "id": i as u64,
                    "argv": args,
                    "cwd": a.project.to_string_lossy(),
                    "env": cs[i].env.iter().map(|(k, v)| [k, v]).collect::<Vec<_>>(),
                })
                .to_string()
            })
            .collect();
        let writer = slean_base::thread::spawn(move || {
            for r in reqs {
                if writeln!(stdin, "{r}").is_err() {
                    break;
                }
            }
            // the input's end: the worker answers what it runs and ends
        });
        let answers = read_answers(stdout);
        let _ = writer.join();
        let _ = child.wait();
        for i in batch {
            match answers.get(&(i as u64)) {
                Some(Ok((exit, so, se))) => {
                    results[i] = Some(Outcome {
                        exit: *exit,
                        stdout: normalized(so, out),
                        stderr: normalized(se, out),
                    })
                }
                Some(Err(why)) if why == LEAVES => alone.push(i),
                Some(Err(why)) => {
                    declined_why.insert(i, why.clone());
                    pending.push_back(i);
                }
                None => pending.push_back(i),
            }
        }
        // a worker that answered nothing ran nothing: the next would not either
        if pending.len() == order.len() {
            break;
        }
    }
    if !pending.is_empty() {
        let names: Vec<String> = pending
            .iter()
            .take(10)
            .map(|&i| {
                format!(
                    "{} ({})",
                    cs[i].source,
                    declined_why.get(&i).map_or("no answer", String::as_str)
                )
            })
            .collect();
        return Err(format!(
            "{} compiles no worker ran, e.g. {}",
            pending.len(),
            names.join(", ")
        ));
    }
    if alone.len() * 100 > cs.len().max(100) {
        return Err(format!(
            "{} of {} modules left for a process of their own: the sessions ran too few",
            alone.len(),
            cs.len()
        ));
    }
    for &i in &alone {
        results[i] = Some(run_alone(a, lean, &cs[i], out, &cache));
    }
    if !alone.is_empty() {
        let mut names: Vec<&str> = alone.iter().map(|&i| cs[i].source.as_str()).collect();
        names.sort_unstable();
        println!(
            "  in a process of their own (spec 044 FR48): {}",
            names.join(", ")
        );
    }
    Ok(results
        .into_iter()
        .map(|o| o.expect("every compile answered"))
        .collect())
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let a = parse_args(args)?;
    let mut cs = compiles(&a.project)?;
    if !a.filter.is_empty() {
        cs.retain(|c| a.filter.iter().any(|f| c.source.contains(f.as_str())));
    }
    if cs.is_empty() {
        return Err(format!(
            "sessions-shuffled: no module compile in {}'s build traces (build it first)",
            a.project.display()
        ));
    }
    // (spec 044 FR48: no build runs these beside others)
    let all = cs.len();
    let named = |c: &Compile| {
        let text = std::fs::read_to_string(a.project.join(&c.source)).ok();
        text.and_then(|text| slean_base::own_process::named_in(&text))
            .is_some()
    };
    cs.retain(|c| !named(c));
    if cs.is_empty() {
        return Err("sessions-shuffled: each module has a process of its own in a build".into());
    }
    let lean = a.lean.clone().unwrap_or_else(|| cs[0].lean.clone());
    let work = std::fs::canonicalize(".")
        .map_err(|e| e.to_string())?
        .join(&a.work);
    println!(
        "sessions-shuffled: {} modules of {}; {} others have a process of their own in a build from the start (spec 044 FR48)",
        cs.len(),
        a.project.display(),
        all - cs.len()
    );
    let t = std::time::Instant::now();
    let fresh_out = work.join("fresh");
    let fresh = fresh_run(&a, &lean, &cs, &fresh_out)?;
    // a module the project built that fails here compares nothing (its sessions fail the same
    // way): the run fails with it (a package whose packs were merged into one pack after its build
    // leaves its modules' setup files naming packs that are gone: build it with SLEAN_PACK=0)
    let failed = fresh.iter().filter(|o| o.exit != 0).count();
    println!(
        "  fresh processes: {failed} failed, {:.1} s",
        t.elapsed().as_secs_f64()
    );
    // the first failure's output, so that a run that fails everywhere says why
    if let Some((c, o)) = cs.iter().zip(&fresh).find(|(_, o)| o.exit != 0) {
        let text = String::from_utf8_lossy(if o.stderr.is_empty() {
            &o.stdout
        } else {
            &o.stderr
        })
        .lines()
        .take(5)
        .collect::<Vec<_>>()
        .join("\n    ");
        println!(
            "  first failure: {} (exit {}):\n    {text}",
            c.source.as_str(),
            o.exit
        );
    }
    let mut differences = Vec::new();
    for &seed in &a.seeds {
        let t = std::time::Instant::now();
        let out = work.join(format!("seed-{seed}"));
        let order = shuffled(cs.len(), seed);
        let sess = sessions_run(&a, &lean, &cs, &order, &out)?;
        let mut diffs: Vec<String> = Vec::new();
        for (i, (f, s)) in fresh.iter().zip(&sess).enumerate() {
            if f != s {
                let what = if f.exit != s.exit {
                    let (out, err) = (apart(&f.stdout, &s.stdout), apart(&f.stderr, &s.stderr));
                    format!("exit {} vs {}: {out}; {err}", f.exit, s.exit)
                } else if f.stdout != s.stdout {
                    format!("standard output: {}", apart(&f.stdout, &s.stdout))
                } else {
                    format!("standard error: {}", apart(&f.stderr, &s.stderr))
                };
                diffs.push(format!("{}: {what}", cs[i].source));
            }
        }
        // The modules with other `.olean` files, and nothing else other.
        let mut vary: BTreeMap<usize, Vec<String>> = BTreeMap::new();
        for (f, how) in artifact_differences(&fresh_out, &out) {
            let of = |c: &Compile| oleans(c, &a.project).iter().any(|(_, o)| *o == f);
            let line = format!("{}: {how}", f.display());
            match cs.iter().position(of) {
                Some(i) if fresh[i] == sess[i] && how == "differs" => {
                    vary.entry(i).or_default().push(line);
                }
                _ => diffs.push(line),
            }
        }
        let few = vary.len() <= VARY;
        for (i, mut lines) in vary {
            let ways = (&*fresh_out, &*out);
            let why = match few {
                true => varies_by_itself(&a, &lean, (&cs, i), ways, &work.join("varies")).err(),
                false => Some("one of many".to_string()),
            };
            match why {
                Some(why) => {
                    lines[0].push_str(&format!(" ({why})"));
                    diffs.append(&mut lines);
                }
                None => println!(
                    "  {}: fresh processes write its `.olean` in more than one way; a session writes theirs where each command waits for the one before it",
                    cs[i].source
                ),
            }
        }
        println!(
            "  seed {seed} (sessions, {} at a time): {} differences, {:.1} s",
            a.at_once,
            diffs.len(),
            t.elapsed().as_secs_f64()
        );
        differences.extend(diffs.into_iter().map(|d| format!("seed {seed}: {d}")));
    }
    if differences.is_empty() && failed == 0 {
        println!(
            "sessions-shuffled: byte-identical, {} modules in {} orders",
            cs.len(),
            a.seeds.len()
        );
        return Ok(());
    }
    for d in differences.iter().take(40) {
        println!("  {d}");
    }
    if differences.is_empty() {
        return Err(format!(
            "sessions-shuffled: {failed} of {} modules failed in fresh processes, so were not compared",
            cs.len()
        ));
    }
    Err(format!(
        "sessions-shuffled: {} differences from fresh processes (spec 044 FR15){}",
        differences.len(),
        if failed > 0 {
            format!("; {failed} modules failed in fresh processes, not compared")
        } else {
            String::new()
        }
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 044 FR15: a difference is shown where it is.
    #[test]
    fn outputs_are_apart_at_their_first_other_line() {
        let says = apart(b"a\nb\nc\n", b"a\nx\nc\n");
        assert_eq!(says, "x\n    in a fresh process: b");
        assert_eq!(
            apart(b"a\nb\n", b"a\n"),
            "nothing\n    in a fresh process: b"
        );
    }

    /// spec 044 FR15: a module's compile is read from its trace's log line.
    #[test]
    fn a_trace_command_line_is_parsed() {
        let c = parse_command_line(
            ".> LEAN_PATH=/p/a:/p/b SLEAN_PACK=0 /tc/bin/lean /p/M.lean -o /p/.lake/build/lib/lean/M.olean -i /p/.lake/build/lib/lean/M.ilean --setup /p/.lake/build/ir/M.setup.json --json",
        )
        .expect("a compile");
        assert_eq!(
            c.env,
            vec![
                ("LEAN_PATH".to_string(), "/p/a:/p/b".to_string()),
                ("SLEAN_PACK".to_string(), "0".to_string())
            ]
        );
        assert_eq!(c.lean, "/tc/bin/lean");
        assert_eq!(c.args[0], "/p/M.lean");
        assert_eq!(c.source, "/p/M.lean");
        let r = redirect(&c.args, Path::new("/p"), Path::new("/w/run"));
        assert_eq!(r[2], "/w/run/.lake/build/lib/lean/M.olean");
        assert_eq!(r[4], "/w/run/.lake/build/lib/lean/M.ilean");
        assert_eq!(r[6], "/p/.lake/build/ir/M.setup.json");
        assert!(parse_command_line(".> cc -c x.c -o x.o").is_none());
    }

    /// spec 044 FR15: a package's `moreLeanArgs` (`-D` options) come before the source file in its
    /// modules' command lines; such a module is compared too (it was skipped: every module of a
    /// library with options).
    #[test]
    fn a_command_line_with_options_before_its_source_is_parsed() {
        let c = parse_command_line(
            ".> LEAN_PATH=/p/a /tc/bin/lean -DmaxRecDepth=2000 -Dlinter.unusedVariables=false /p/M.lean -o /p/.lake/build/lib/lean/M.olean --setup /p/.lake/build/ir/M.setup.json --json",
        )
        .expect("a compile");
        assert_eq!(c.source, "/p/M.lean");
        assert_eq!(c.args[0], "-DmaxRecDepth=2000");
        let r = redirect(&c.args, Path::new("/p"), Path::new("/w/run"));
        assert_eq!(r[4], "/w/run/.lake/build/lib/lean/M.olean");
        // The module's own `.olean` files, by which a difference is known for its.
        let files = oleans(&c, Path::new("/p"));
        let files: Vec<_> = files.iter().map(|(_, f)| f.to_str().unwrap()).collect();
        assert_eq!(
            files,
            ["", ".server", ".private"].map(|part| format!(".lake/build/lib/lean/M.olean{part}"))
        );
    }

    /// spec 044 FR15: a panic's message compares without its backtrace, whose addresses are its process's; and a module that runs `lean`
    /// by its name gets the toolchain's.
    #[test]
    fn runs_print_no_backtraces_and_find_the_toolchain_s_lean() {
        let c = Compile {
            env: vec![],
            lean: "lean".into(),
            args: vec!["A.lean".into()],
            source: "A.lean".into(),
        };
        let env = run_env("/tc/bin/lean", &c, Path::new("/cache"));
        if std::env::var_os("LEAN_BACKTRACE").is_none() {
            assert!(env.contains(&("LEAN_BACKTRACE".into(), "0".into())));
        }
        assert!(env.contains(&("SLEAN_PACK".into(), "0".into())));
        let path = env.iter().find(|(k, _)| k == "PATH").map(|(_, v)| v);
        let first = path.and_then(|p| std::env::split_paths(p).next());
        assert_eq!(first.as_deref(), Some(Path::new("/tc/bin")));
    }

    /// spec 044 FR15: a seed's order is a permutation, the same on every run; two seeds differ.
    #[test]
    fn seeded_shuffles_are_permutations_and_repeat() {
        let a = shuffled(1000, 1);
        let mut s = a.clone();
        s.sort();
        assert_eq!(s, (0..1000).collect::<Vec<_>>());
        assert_eq!(a, shuffled(1000, 1));
        assert_ne!(a, shuffled(1000, 2));
    }

    /// spec 044 FR15: a worker's answers are read by id, outputs and declines alike.
    #[test]
    fn answers_are_read_by_id() {
        let mut bytes = Vec::new();
        bytes.extend_from_slice(b"{\"id\": 7, \"exit\": 1, \"stdout\": 3, \"stderr\": 2}\nabcde");
        bytes.extend_from_slice(b"{\"id\": 3, \"declined\": \"the worker retires\"}\n");
        let a = read_answers(&bytes[..]);
        assert_eq!(a[&7], Ok((1, b"abc".to_vec(), b"de".to_vec())));
        assert_eq!(a[&3], Err("the worker retires".to_string()));
    }

    /// spec 044 FR15: an artifact differing in one byte, or present in one run only, is a
    /// difference; a `.slean` file is not compared.
    #[test]
    fn artifacts_differing_in_a_byte_are_differences() {
        let base = std::env::temp_dir().join(format!("sessions-shuffled-{}", std::process::id()));
        let (a, b) = (base.join("a"), base.join("b"));
        for d in [&a, &b] {
            std::fs::create_dir_all(d.join("M")).unwrap();
        }
        std::fs::write(a.join("M/X.olean"), b"same").unwrap();
        std::fs::write(b.join("M/X.olean"), b"same").unwrap();
        std::fs::write(a.join("M/X.slean"), b"one").unwrap();
        std::fs::write(b.join("M/X.slean"), b"two").unwrap();
        assert!(artifact_differences(&a, &b).is_empty());
        std::fs::write(b.join("M/X.olean"), b"samf").unwrap();
        std::fs::write(b.join("M/Y.ilean"), b"new").unwrap();
        let d = artifact_differences(&a, &b);
        let _ = std::fs::remove_dir_all(&base);
        let is = |f: &str, how| (PathBuf::from(f), how);
        assert_eq!(
            d,
            [
                is("M/X.olean", "differs"),
                is("M/Y.ilean", "only in the sessions' run")
            ]
        );
    }
}
