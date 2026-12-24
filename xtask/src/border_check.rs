//! `cargo xtask border-check`: packages that stock Lean built used by slean, and the reverse.
//!
//! Each workspace given is built by stock Lean (`stock`), by slean (`slean`: a `.slean` for each module) and
//! by slean with `SLEAN_PACK=0` (`slean-olean`: stock's files); a fourth copy has the files that slean's
//! packs give back in the packs' place (`back`). Then, all of them, whatever failed before:
//!
//! - the builds' exit codes and messages;
//! - the modules: `slean-olean`'s against stock's (`slean_olean::equiv`), `back`'s against `slean-olean`'s
//!   byte for byte;
//! - what a file sees that imports them all, by each side's `lean` on each copy: every constant with its
//!   type and value, documentation, positions, and the entries of every extension but the compiler's
//!   ([`PROBE`]; the module comparison above covers the compiled code, whose lifted functions can come
//!   out in another number, spec 001 DEC-9);
//! - each side's `leanchecker` on each copy;
//! - each side's `lake build` on the other's copy: nothing is built again;
//! - after an edit, the other side's `lake build`, and the first side's after one more.
//!
//! With `--older DIR`, a slean's toolchain of before: what it built, in both forms, is built again by this
//! slean, with stock's result, and `lean` alone refuses it or sees what the older slean saw in it. An
//! `.olean` file has no place for who wrote it, so `lean` alone takes an older one's contents as they are.

use crate::util::{self, Args};
use slean_base::names::Name;
use slean_oracle::olean_store::ir_same;
use std::collections::BTreeMap;
use std::io::Read as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

pub const USAGE: &str = "  border-check --toolchain DIR --stock DIR --workspace DIR... [--older DIR]... [--out DIR]
      Workspaces (with their dependencies in .lake/packages) built by one side and used by the other:
      messages, modules, what a file that imports them sees, leanchecker, builds on top, after edits too.
      Goes on after a failure; ends with the list of all.
";

/// How long one command may take.
const LIMIT: Duration = Duration::from_secs(1800);

/// The commands of a file that imports every module of a workspace: what it sees of them.
const PROBE: &str = r#"
open Lean

def bodyHash (proofs : Bool) : ConstantInfo → UInt64
  | .defnInfo v => mixHash v.value.hash (hash (repr v.safety).pretty)
  | .thmInfo v => if proofs then v.value.hash else 1
  | .opaqueInfo v => v.value.hash
  | .inductInfo v => mixHash (hash v.ctors) (hash [v.numParams, v.numIndices, v.numNested])
  | .ctorInfo v => mixHash (hash v.induct) (hash [v.cidx, v.numParams, v.numFields])
  | .recInfo v => v.rules.foldl (fun h r => mixHash h r.rhs.hash) (hash v.all)
  | _ => 7

def theirs (n : Name) : Bool := !#[`Init, `Std, `Lean, `Lake].contains n.getRoot

#eval show CoreM Unit from do
  let env ← getEnv
  let mods := env.header.moduleNames
  let mut names : Array Name := #[]
  for i in [0:mods.size] do
    if theirs mods[i]! then names := names ++ env.header.moduleData[i]!.constNames
  names := names.qsort (fun a b => a.toString < b.toString)
  let mut statements : UInt64 := 1
  let mut bodies : UInt64 := 1
  let mut proofs : UInt64 := 1
  let mut docs : UInt64 := 1
  let mut documented := 0
  let mut places : UInt64 := 1
  for n in names do
    let some ci := env.find? n | throwError "no {n}"
    statements := mixHash statements (mixHash (hash n) (mixHash (hash ci.levelParams) ci.type.hash))
    bodies := mixHash bodies (bodyHash false ci)
    proofs := mixHash proofs (bodyHash true ci)
    if let some d ← findDocString? env n then
      docs := mixHash docs (hash d)
      documented := documented + 1
    if let some r ← findDeclarationRanges? n then
      places := mixHash places (hash [r.range.pos.line, r.range.pos.column, r.selectionRange.endPos.line])
  IO.println s!"constants {names.size} statements {statements} bodies {bodies}"
  IO.println s!"docs {documented} {docs} places {places}"
  IO.println s!"proofs {proofs}"
  for i in [0:mods.size] do
    if theirs mods[i]! then
      let d := env.header.moduleData[i]!
      let entries := d.entries.filterMap fun (n, es) =>
        if n.toString.contains ".Compiler." || n == `Lean.IR.declMapExt then none
        else some s!"{n} {es.size}"
      IO.println s!"{mods[i]!}: {d.constNames.size} {(entries.qsort (· < ·)).toList}"
"#;

/// What was looked at, and what was wrong.
struct Report {
    wrong: Vec<String>,
    looked_at: usize,
}

impl Report {
    fn say(&mut self, what: &str, result: Result<(), String>) {
        self.looked_at += 1;
        match result {
            Ok(()) => println!("ok     {what}"),
            Err(why) => {
                println!(
                    "WRONG  {what}\n         {}",
                    why.replace('\n', "\n         ")
                );
                self.wrong.push(format!("{what}: {}", first_lines(&why, 3)));
            }
        }
    }
}

fn first_lines(text: &str, n: usize) -> String {
    text.lines().take(n).collect::<Vec<_>>().join(" / ")
}

/// One of the two Leans, or an older slean, as it is run here.
#[derive(Clone)]
struct Side {
    toolchain: PathBuf,
    env: Vec<(&'static str, &'static str)>,
    /// A home of the run's own: no cache or key of this machine's user is read.
    home: PathBuf,
}

/// What a command did.
struct Ran {
    code: Option<i32>,
    text: String,
}

impl Side {
    fn run(&self, dir: &Path, program: &str, args: &[String], lean_path: Option<&str>) -> Ran {
        let bin = self.toolchain.join("bin");
        static RUNS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
        let run = RUNS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let log = dir.join(format!(".border-{program}-{run}.log"));
        let failed = |e: std::io::Error| Ran {
            code: None,
            text: format!("{program}: {e}"),
        };
        let out = match std::fs::File::create(&log) {
            Ok(f) => f,
            Err(e) => return failed(e),
        };
        let err = match out.try_clone() {
            Ok(f) => f,
            Err(e) => return failed(e),
        };
        let mut c = Command::new(bin.join(program));
        c.args(args)
            .current_dir(dir)
            .env_clear()
            .env(
                "PATH",
                format!("{}:/usr/local/bin:/usr/bin:/bin", bin.display()),
            )
            .env("HOME", &self.home)
            .env("LANG", "C.UTF-8")
            // (nothing built elsewhere: Reservoir's builds of the dependencies)
            .env("LAKE_NO_CACHE", "true")
            .envs(crate::checks::crashes_noted())
            .envs(self.env.iter().copied())
            .stdin(Stdio::null())
            .stdout(out)
            .stderr(err);
        if let Some(p) = lean_path {
            c.env("LEAN_PATH", p);
        }
        let mut child = match util::own_process_group(&mut c).spawn() {
            Ok(c) => c,
            Err(e) => return failed(e),
        };
        let end = Instant::now() + LIMIT;
        let code = loop {
            match child.try_wait() {
                Ok(Some(s)) => break s.code(),
                Ok(None) if Instant::now() < end => std::thread::sleep(Duration::from_millis(20)),
                _ => {
                    util::kill_process_group(&mut child);
                    let _ = child.wait();
                    return Ran {
                        code: None,
                        text: format!("{program}: no end after {} s", LIMIT.as_secs()),
                    };
                }
            }
        };
        let text = std::fs::read(&log).unwrap_or_default();
        let _ = std::fs::remove_file(&log);
        // (the workspace's place says nothing)
        let text = String::from_utf8_lossy(&text).replace(&*dir.to_string_lossy(), "WS");
        Ran { code, text }
    }

    fn lake(&self, ws: &Path, args: &[&str]) -> Ran {
        let args: Vec<String> = args.iter().map(|a| a.to_string()).collect();
        self.run(ws, "lake", &args, None)
    }

    fn lean(&self, ws: &Path, file: &str) -> Ran {
        self.run(ws, "lean", &[file.to_string()], Some(&lean_path(ws)))
    }
}

/// The library directories of the workspace `ws` and its packages, the workspace's first.
fn libraries(ws: &Path) -> Vec<PathBuf> {
    let mut packages: Vec<PathBuf> = std::fs::read_dir(ws.join(".lake/packages"))
        .map(|rd| rd.flatten().map(|e| e.path()).collect())
        .unwrap_or_default();
    packages.sort();
    std::iter::once(ws.to_path_buf())
        .chain(packages)
        .map(|p| p.join(".lake/build/lib/lean"))
        .filter(|p| p.is_dir())
        .collect()
}

fn lean_path(ws: &Path) -> String {
    let dirs = libraries(ws);
    let dirs: Vec<String> = dirs.iter().map(|d| d.display().to_string()).collect();
    dirs.join(":")
}

/// The files of a module, by the module's path: `.olean` and its other parts, or its `.slean`.
const PARTS: [&str; 5] = [
    ".olean",
    ".olean.server",
    ".olean.private",
    ".ir.sig",
    ".ir",
];

/// The modules of `lib` in files of their own, by name: the path of each without its files' suffixes. (A package's
/// pack is no module's file, whatever its name.)
fn modules(lib: &Path) -> BTreeMap<Name, PathBuf> {
    let mut files = Vec::new();
    util::walk(lib, &mut files);
    let mut out = BTreeMap::new();
    for f in files {
        let s = f.to_string_lossy();
        let Some(stem) = s
            .strip_suffix(".olean")
            .or_else(|| s.strip_suffix(".slean"))
        else {
            continue;
        };
        let head = |f: &PathBuf| {
            let mut head = [0; 16];
            let read = std::fs::File::open(f).and_then(|mut f| f.read_exact(&mut head));
            read.map(|()| head).unwrap_or_default()
        };
        if slean_pack::raw::is_package(&head(&f)) {
            continue;
        }
        let stem = PathBuf::from(stem);
        let name = stem
            .strip_prefix(lib)
            .ok()
            .and_then(slean_base::modname::of_path);
        if let Some(name) = name {
            out.insert(name, stem);
        }
    }
    out
}

fn part(stem: &Path, suffix: &str) -> PathBuf {
    PathBuf::from(format!("{}{suffix}", stem.display()))
}

/// Lake's report without what differs from run to run: each target's lines together, by target, without
/// counts and times.
fn messages(text: &str) -> String {
    let mut blocks: Vec<String> = Vec::new();
    for line in text.lines() {
        let mark = line.chars().next().unwrap_or(' ');
        if "✔✖⚠ℹ".contains(mark) || blocks.is_empty() || line.starts_with("Build completed")
        {
            blocks.push(String::new());
        }
        let line = match line.split_once("] ") {
            Some((_, rest)) if "✔✖⚠ℹ".contains(mark) => {
                let rest = rest.rsplit_once(" (").map_or(rest, |(r, _)| r);
                if mark == '✔' {
                    continue;
                }
                format!("{mark} {rest}")
            }
            _ if line.starts_with("trace: .>") => continue,
            _ if line.starts_with("Build completed") => "Build completed".to_string(),
            _ => line.to_string(),
        };
        let block = blocks.last_mut().expect("one");
        block.push_str(&line);
        block.push('\n');
    }
    blocks.retain(|b| !b.is_empty());
    blocks.sort();
    blocks.concat()
}

/// How `b` differs from `a`, the lines of one alone first.
fn differ(a: &str, b: &str) -> Result<(), String> {
    if a == b {
        return Ok(());
    }
    Err(slean_oracle::normalize::line_diff(a, b, 24))
}

fn same_run(a: &Ran, b: &Ran) -> Result<(), String> {
    if a.code != b.code {
        let text = first_lines(&b.text, 30);
        return Err(format!("exit {:?}, not {:?}: {text}", b.code, a.code));
    }
    differ(&messages(&a.text), &messages(&b.text))
}

/// No module was built again. (Objects and what is linked of them are each toolchain's own: their traces
/// name the slean that compiled them.)
fn nothing_built(r: &Ran) -> Result<(), String> {
    let native = |l: &str| {
        [":c.o", ":exe", ":shared", ":static", ":dynlib"]
            .iter()
            .any(|f| l.contains(f))
    };
    let built: Vec<&str> = r
        .text
        .lines()
        .filter(|l| l.contains("] Built ") && !native(l))
        .collect();
    match (r.code, built.as_slice()) {
        (Some(0), []) => Ok(()),
        (Some(0), some) => Err(format!(
            "{} built again: {}",
            some.len(),
            some[..some.len().min(5)].join(", ")
        )),
        (code, _) => Err(format!("exit {code:?}: {}", first_lines(&r.text, 30))),
    }
}

/// `from` copied to `to`, links kept.
fn copy(from: &Path, to: &Path) -> Result<(), String> {
    let _ = std::fs::remove_dir_all(to);
    util::copy_tree(from, to)
}

/// Every `.slean` of `ws` replaced by the files it gives back, `.ilean` included.
fn give_back(ws: &Path) -> Result<usize, String> {
    let mut n = 0;
    for lib in libraries(ws) {
        for (_, stem) in modules(&lib) {
            let pack = part(&stem, ".slean");
            if !pack.is_file() {
                continue;
            }
            let held = slean_pack::held::Held::Own(pack.clone());
            for (of, bytes) in slean_pack::held::module_files(&held)? {
                let to = of.at(&stem);
                std::fs::write(&to, bytes).map_err(|e| format!("{}: {e}", to.display()))?;
            }
            if let Some(ilean) = slean_pack::ilean::of_module_pack(&pack) {
                let to = part(&stem, ".ilean");
                std::fs::write(&to, ilean).map_err(|e| format!("{}: {e}", to.display()))?;
            }
            std::fs::remove_file(&pack).map_err(|e| format!("{}: {e}", pack.display()))?;
            n += 1;
        }
    }
    Ok(n)
}

/// The module at `stem` as an image: its data parts, and its IR's.
fn image(stem: &Path, suffixes: &[&str]) -> Result<Option<slean_olean::image::Image>, String> {
    let files: Vec<PathBuf> = suffixes
        .iter()
        .map(|s| part(stem, s))
        .filter(|p| p.is_file())
        .collect();
    if files.is_empty() {
        return Ok(None);
    }
    slean_olean::image::Image::open_chain(&files)
        .map(Some)
        .map_err(|e| e.to_string())
}

/// The modules of `b` against those of `a`: the same ones, each the same but for proofs, or, with `bytes`,
/// each file's bytes, or at least the same module, proofs too.
fn same_modules(a: &Path, b: &Path, bytes: bool) -> Result<(), String> {
    let mut wrong = Vec::new();
    let mut n = 0;
    for (la, lb) in libraries(a).iter().zip(libraries(b)) {
        let (ma, mb) = (modules(la), modules(&lb));
        for name in ma.keys().filter(|n| !mb.contains_key(*n)) {
            wrong.push(format!("{name}: only in the first"));
        }
        for (name, sb) in &mb {
            let Some(sa) = ma.get(name) else {
                wrong.push(format!("{name}: only in the second"));
                continue;
            };
            n += 1;
            // (what a build over packs writes shares other terms than a build over `.olean` files, now and
            // then: the same module, proofs too)
            if bytes {
                let read = |s: &Path, suffix| std::fs::read(part(s, suffix)).ok();
                let other = PARTS.iter().find(|x| read(sa, x) != read(sb, x));
                let same = || -> Result<(), String> {
                    let data = &PARTS[..3];
                    match (image(sa, data)?, image(sb, data)?) {
                        (Some(x), Some(y)) => {
                            let r = slean_olean::equiv::equivalent_with(&x, &y, &ir_same);
                            match r.map_err(|e| e.to_string())? {
                                e if e == Default::default() => Ok(()),
                                e => Err(format!("{e:?}")),
                            }
                        }
                        _ => Err("only on one side".into()),
                    }
                };
                if let Some(suffix) = other {
                    let why = match suffix.starts_with(".olean") {
                        true => same(),
                        false => Err("its IR".into()),
                    };
                    if let Err(why) = why {
                        wrong.push(format!("{name}{suffix}: {}", first_lines(&why, 2)));
                    }
                }
                continue;
            }
            let same = || -> Result<(), String> {
                let data = &PARTS[..3];
                if let (Some(x), Some(y)) = (image(sa, data)?, image(sb, data)?) {
                    slean_olean::equiv::equivalent_with(&x, &y, &ir_same)
                        .map_err(|e| e.to_string())?;
                }
                match (image(sa, &PARTS[3..])?, image(sb, &PARTS[3..])?) {
                    (Some(x), Some(y)) if ir_same(&x, &y) => Ok(()),
                    (Some(_), Some(_)) => Err("its IR differs".into()),
                    (None, None) => Ok(()),
                    (x, _) => Err(format!(
                        "IR on {} side only",
                        if x.is_some() { "stock's" } else { "slean's" }
                    )),
                }
            };
            if let Err(why) = same() {
                wrong.push(format!("{name}: {}", first_lines(&why, 2)));
            }
        }
    }
    match wrong.len() {
        0 if n > 0 => Ok(()),
        0 => Err("no modules".into()),
        k => Err(format!("{k} of {n}: {}", wrong[..k.min(12)].join("\n"))),
    }
}

/// The probe of what `ws` holds: a file that imports every module of the workspace and its packages.
fn probe_of(ws: &Path) -> String {
    let mut text = String::from("import Lean\n");
    for lib in libraries(ws) {
        for (name, stem) in modules(&lib) {
            // (a program's module isn't: two `main` are not imported together)
            let ilean = std::fs::read_to_string(part(&stem, ".ilean")).ok();
            let ilean = ilean.or_else(|| {
                let own = slean_pack::ilean::of_module_pack(&part(&stem, ".slean"))?;
                String::from_utf8(own).ok()
            });
            if !ilean.is_some_and(|t| t.contains("\"main\":[")) {
                text.push_str(&format!("import {name}\n"));
            }
        }
    }
    text + PROBE
}

/// The probe's answer without what its proofs are, which two Leans may write differently.
fn but_for_proofs(text: &str) -> String {
    let lines = text.lines().filter(|l| !l.starts_with("proofs "));
    lines.map(|l| format!("{l}\n")).collect()
}

/// What `side`'s `leanchecker` says of every module of `ws`. Stock Lean's crashes on modules of which one
/// imports the other (leanprover/lean4#17082): it is given one at a time, but for those whose name
/// stands for all below it (with `one_by_one`).
fn checked(side: &Side, ws: &Path, one_by_one: bool) -> Result<(), String> {
    let mut names: Vec<Name> = Vec::new();
    for lib in libraries(ws) {
        names.extend(modules(&lib).into_keys());
    }
    let path = lean_path(ws);
    let says = |names: &[Name]| {
        let args: Vec<String> = names.iter().map(Name::to_string).collect();
        let r = side.run(ws, "leanchecker", &args, Some(&path));
        match r.code {
            Some(0) => Ok(()),
            code => Err(format!(
                "{}: exit {code:?}: {}",
                names[0],
                first_lines(&r.text, 6)
            )),
        }
    };
    if !one_by_one {
        return says(&names);
    }
    let whole = |n: &Name| names.iter().any(|m| m != n && n.is_prefix_of(m));
    let alone: Vec<Name> = names.iter().filter(|n| !whole(n)).cloned().collect();
    let done = util::par_map(&alone, 32, |n| says(std::slice::from_ref(n)));
    let wrong: Vec<String> = done.into_iter().filter_map(Result::err).collect();
    match wrong.len() {
        0 => Ok(()),
        k => Err(format!(
            "{k} of {}: {}",
            alone.len(),
            wrong[..k.min(5)].join("\n")
        )),
    }
}

/// A source file of the workspace's own that others import, and one that none does.
fn to_edit(ws: &Path) -> Vec<PathBuf> {
    let Some(lib) = libraries(ws).into_iter().next() else {
        return Vec::new();
    };
    let names: Vec<Name> = modules(&lib).into_keys().collect();
    let sources: Vec<(String, PathBuf, String)> = names
        .into_iter()
        .filter_map(|n| {
            let f = ws.join(format!("{}.lean", slean_base::modname::stem(&n)));
            let text = std::fs::read_to_string(&f).ok()?;
            Some((n.to_string(), f, text))
        })
        .collect();
    let imported = |n: &str| {
        let line = |l: &str| l.trim_end().split(' ').next_back() == Some(n);
        let named = |t: &str| t.lines().filter(|l| l.contains("import ")).any(line);
        sources.iter().filter(|(_, _, t)| named(t)).count()
    };
    let most = sources.iter().max_by_key(|(n, _, _)| imported(n));
    let none = sources.iter().find(|(n, _, _)| imported(n) == 0);
    let mut out: Vec<PathBuf> = most
        .into_iter()
        .chain(none)
        .map(|(_, f, _)| f.clone())
        .collect();
    out.dedup();
    out
}

/// Adds a definition, a theorem and a command that prints to `files` of `ws`, `n` telling one edit from the
/// next.
fn edit(ws: &Path, files: &[PathBuf], n: usize) -> Result<(), String> {
    for (i, f) in files.iter().enumerate() {
        let f = ws.join(f);
        let text = std::fs::read_to_string(&f).map_err(|e| format!("{}: {e}", f.display()))?;
        let name = format!("borderCheck{i}_{n}");
        let added = format!(
            "\n/-- Added by the border check. -/\ndef {name} : Nat := {n}\n\n/-- Added too. -/\n\
             theorem {name}_nonneg : 0 ≤ {name} := Nat.zero_le _\n\n#eval {name} + 1\n"
        );
        std::fs::write(&f, text + &added).map_err(|e| format!("{}: {e}", f.display()))?;
    }
    Ok(())
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let mut lists: BTreeMap<String, Vec<PathBuf>> = BTreeMap::new();
    let mut rest = Vec::new();
    let mut args = args;
    while let Some(a) = args.next() {
        match a.as_str() {
            "--workspace" | "--older" => {
                let dir = args.next().ok_or(USAGE)?;
                lists.entry(a).or_default().push(PathBuf::from(dir));
            }
            _ => rest.push(a),
        }
    }
    let args = Args::parse(rest.into_iter(), &["toolchain", "stock", "out"])?;
    args.check(&["toolchain", "stock", "out"])?;
    let dir = |name: &str| -> Result<PathBuf, String> {
        let d = PathBuf::from(args.value(name).ok_or(USAGE)?);
        d.canonicalize()
            .map_err(|e| format!("{}: {e}", d.display()))
    };
    let (toolchain, stock) = (dir("toolchain")?, dir("stock")?);
    let out = args.value("out").map_or_else(
        || std::env::temp_dir().join(format!("slean-border-{}", std::process::id())),
        PathBuf::from,
    );
    std::fs::create_dir_all(&out).map_err(|e| format!("{}: {e}", out.display()))?;
    let out = out.canonicalize().map_err(|e| e.to_string())?;
    let mut report = Report {
        wrong: Vec::new(),
        looked_at: 0,
    };
    let older = lists.remove("--older").unwrap_or_default();
    for ws in lists.remove("--workspace").unwrap_or_default() {
        let name = ws
            .file_name()
            .map_or_else(String::new, |n| n.to_string_lossy().into_owned());
        let dir = out.join(&name);
        let r = workspace(&ws, &dir, &toolchain, &stock, &older, &name, &mut report);
        if let Err(e) = r {
            report.say(&format!("{name}: the check itself"), Err(e));
        }
    }
    println!(
        "\nborder-check: {} looked at, {} wrong",
        report.looked_at,
        report.wrong.len()
    );
    for w in &report.wrong {
        println!("- {w}");
    }
    match report.wrong.len() {
        0 => Ok(()),
        n => Err(format!("border-check: {n} wrong")),
    }
}

fn workspace(
    ws: &Path,
    dir: &Path,
    toolchain: &Path,
    stock: &Path,
    older: &[PathBuf],
    name: &str,
    report: &mut Report,
) -> Result<(), String> {
    let _ = std::fs::remove_dir_all(dir);
    let side = |home: &str,
                toolchain: &Path,
                env: &[(&'static str, &'static str)]|
     -> Result<Side, String> {
        let home = dir.join("home").join(home);
        std::fs::create_dir_all(&home).map_err(|e| e.to_string())?;
        Ok(Side {
            toolchain: toolchain.to_path_buf(),
            env: env.to_vec(),
            home,
        })
    };
    // (no download: a workspace is built from its sources)
    const OFF: (&str, &str) = ("SLEAN_CDN", "0");
    const OLEAN: (&str, &str) = ("SLEAN_PACK", "0");
    let theirs = side("stock", stock, &[])?;
    let ours = side("slean", toolchain, &[OFF])?;
    let ours_olean = side("slean-olean", toolchain, &[OFF, OLEAN])?;
    let at = |copy: &str| dir.join(copy);
    let mut builds = Vec::new();
    for (copy_name, side) in [
        ("stock", &theirs),
        ("slean", &ours),
        ("slean-olean", &ours_olean),
    ] {
        copy(ws, &at(copy_name))?;
        builds.push(side.lake(&at(copy_name), &["build"]));
    }
    if builds[0].code != Some(0) {
        return Err(format!(
            "stock Lean does not build it: {}",
            first_lines(&builds[0].text, 40)
        ));
    }
    report.say(
        &format!("{name}: slean's build"),
        same_run(&builds[0], &builds[1]),
    );
    report.say(
        &format!("{name}: slean's build with .olean files"),
        same_run(&builds[0], &builds[2]),
    );
    copy(&at("slean"), &at("back"))?;
    report.say(
        &format!("{name}: the files that slean's packs give back"),
        give_back(&at("back")).and_then(|n| if n > 0 { Ok(()) } else { Err("no pack".into()) }),
    );
    report.say(
        &format!("{name}: slean's .olean files are stock's modules"),
        same_modules(&at("stock"), &at("slean-olean"), false),
    );
    report.say(
        &format!("{name}: the packs give back the .olean files"),
        same_modules(&at("slean-olean"), &at("back"), true),
    );
    // What a file sees that imports them: all that stock Lean built, whatever is there.
    let text = probe_of(&at("stock"));
    let probe = |side: &Side, copy: &str| -> Result<Ran, String> {
        std::fs::write(at(copy).join("BorderProbe.lean"), &text).map_err(|e| e.to_string())?;
        Ok(side.lean(&at(copy), "BorderProbe.lean"))
    };
    let right = probe(&theirs, "stock")?;
    if right.code != Some(0) {
        return Err(format!(
            "stock Lean's probe fails: {}",
            first_lines(&right.text, 20)
        ));
    }
    let seen = |r: Ran, own: bool| -> Result<(), String> {
        if r.code != Some(0) {
            return Err(format!("exit {:?}: {}", r.code, first_lines(&r.text, 20)));
        }
        match own {
            true => differ(&right.text, &r.text),
            false => differ(&but_for_proofs(&right.text), &but_for_proofs(&r.text)),
        }
    };
    for (who, side) in [("stock's lean", &theirs), ("slean's lean", &ours)] {
        for copy in ["stock", "slean-olean", "back", "slean"] {
            if copy == "stock" && who == "stock's lean" || copy == "slean" && who == "stock's lean"
            {
                continue;
            }
            let r = probe(side, copy).and_then(|r| seen(r, copy == "stock"));
            report.say(&format!("{name}: what {who} sees of {copy}"), r);
        }
    }
    for (who, side, copies) in [
        (
            "stock's leanchecker",
            &theirs,
            &["stock", "slean-olean", "back"][..],
        ),
        (
            "slean's leanchecker",
            &ours,
            &["stock", "slean-olean", "back", "slean"][..],
        ),
    ] {
        for copy in copies {
            let one_by_one = who.starts_with("stock");
            report.say(
                &format!("{name}: {who} on {copy}"),
                checked(side, &at(copy), one_by_one),
            );
        }
    }
    // The other side builds on top: nothing, then an edit, then the first side after one more.
    let files: Vec<PathBuf> = to_edit(&at("stock"))
        .iter()
        .filter_map(|f| f.strip_prefix(at("stock")).ok().map(Path::to_path_buf))
        .collect();
    let mut right = Vec::new();
    copy(&at("stock"), &at("turns-right"))?;
    for n in 1..=2 {
        edit(&at("turns-right"), &files, n)?;
        right.push(theirs.lake(&at("turns-right"), &["build"]));
    }
    let right_probe = probe(&theirs, "turns-right")?;
    for (first, from, second, title) in [
        (&theirs, "stock", &ours, "slean on stock's build"),
        (
            &theirs,
            "stock",
            &ours_olean,
            "slean, with .olean files, on stock's build",
        ),
        (
            &ours_olean,
            "slean-olean",
            &theirs,
            "stock on slean's build with .olean files",
        ),
    ] {
        copy(&at(from), &at("turns"))?;
        let r = second.lake(&at("turns"), &["build"]);
        report.say(
            &format!("{name}: {title}: nothing to do"),
            nothing_built(&r),
        );
        edit(&at("turns"), &files, 1)?;
        let r = second.lake(&at("turns"), &["build"]);
        report.say(
            &format!("{name}: {title}: after an edit"),
            same_run(&right[0], &r),
        );
        edit(&at("turns"), &files, 2)?;
        let r = first.lake(&at("turns"), &["build"]);
        report.say(
            &format!("{name}: {title}: the first side after another"),
            same_run(&right[1], &r),
        );
        let r = probe(first, "turns")
            .and_then(|r| differ(&but_for_proofs(&right_probe.text), &but_for_proofs(&r.text)));
        report.say(&format!("{name}: {title}: what is there then"), r);
    }
    for old in older {
        let what = old
            .file_name()
            .map_or_else(String::new, |n| n.to_string_lossy().into_owned());
        for (form, env) in [(".slean", &[OFF][..]), (".olean", &[OFF, OLEAN][..])] {
            let title = format!("{name}: a build of {what} with {form} files");
            let was = side(&format!("{what}-{}", &form[1..]), old, env)?;
            copy(ws, &at("older"))?;
            let r = was.lake(&at("older"), &["build"]);
            if r.code != Some(0) {
                report.say(
                    &title,
                    Err(format!(
                        "the old build: exit {:?}: {}",
                        r.code,
                        first_lines(&r.text, 12)
                    )),
                );
                continue;
            }
            // (`lean` by itself: refused, or it sees what the slean that built the files saw in
            // them. An older slean's pack of the package isn't there for it, and an `.olean` file
            // carries no mark of who wrote it)
            let before = probe(&was, "older")?;
            let r = probe(&ours, "older")?;
            let words = ["incompatible header", "unknown module prefix"];
            let refused = r.code == Some(1) && words.iter().any(|w| r.text.contains(w));
            let alone = if before.code != Some(0) {
                Err(format!(
                    "the older lean's probe: exit {:?}: {}",
                    before.code,
                    first_lines(&before.text, 20)
                ))
            } else if refused {
                Ok(())
            } else if r.code != Some(0) {
                Err(format!("exit {:?}: {}", r.code, first_lines(&r.text, 20)))
            } else {
                differ(&before.text, &r.text)
            };
            report.say(&format!("{title}: lean alone"), alone);
            let now = side(&format!("{what}-{}-now", &form[1..]), toolchain, env)?;
            let r = now.lake(&at("older"), &["build"]);
            let code = match r.code {
                Some(0) => Ok(()),
                code => Err(format!("exit {code:?}: {}", first_lines(&r.text, 20))),
            };
            report.say(&format!("{title}: built by this slean"), code);
            let r = probe(&ours, "older").and_then(|r| seen(r, false));
            report.say(&format!("{title}: what is there then"), r);
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 040 FR109: two of Lake's reports are the same whatever the order, the counts and the times, and
    /// another message, or one less, tells them apart.
    #[test]
    fn lakes_reports_compare_without_counts_and_times() {
        let one = "✔ [1/4] Built A (20ms)\n⚠ [2/4] Built B (1.2s)\nwarning: B.lean:1:0: unused\n\
                   ℹ [3/4] Built C (3ms)\ninfo: C.lean:2:0: 5\nBuild completed successfully (4 jobs).\n";
        let other = "ℹ [2/4] Replayed C\ninfo: C.lean:2:0: 5\n✔ [3/4] Built A (1.0s)\n\
                     ⚠ [4/4] Built B (2ms)\nwarning: B.lean:1:0: unused\nBuild completed successfully (4 jobs).\n";
        let built = other.replace("Replayed", "Built");
        assert_eq!(messages(one), messages(&built));
        assert_ne!(messages(one), messages(other));
        assert_ne!(messages(one), messages(&built.replace("unused", "used")));
        assert_ne!(
            messages(one),
            messages(&built.replace("info: C.lean:2:0: 5\n", ""))
        );
    }

    /// spec 040 FR109: a module built again counts, an object or a program doesn't, and a build that fails
    /// is no build with nothing to do.
    #[test]
    fn only_modules_built_again_count() {
        let ran = |code, text: &str| Ran {
            code: Some(code),
            text: text.to_string(),
        };
        let native = "✔ [1/3] Built A:c.o (20ms)\n✔ [2/3] Built main:exe (1s)\n";
        assert_eq!(nothing_built(&ran(0, native)), Ok(()));
        let module = format!("{native}✔ [3/3] Built A (1s)\n");
        assert!(nothing_built(&ran(0, &module)).is_err());
        assert!(nothing_built(&ran(1, native)).is_err());
    }
}
