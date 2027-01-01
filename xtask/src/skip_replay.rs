//! spec 043 FR34: `cargo xtask skip-replay`: whether what a module's record says is true. A project is built with
//! records. Then its modules are edited: proofs, statements and definitions are changed, taken out or get another name, and lemmas and definitions are
//! added, many of them with names that a module above had asked for in vain. Every module above runs again: one that its record would have kept has
//! to have the same files and messages as before.
//!
//! The decision is `lake build`'s own ([`slean_pack::changes`]). The modules run each in a `lean` of its own, as Lake
//! starts them, in the order of their imports. One that no longer builds, since a new name makes one of its own
//! ambiguous, leaves its old files to those above it.

use crate::util::{Args, par_map, repo_root, walk};
use slean_base::hash::table::{FxHashMap, FxHashSet};
use slean_base::names::{self, Name};
use slean_base::part::Part;
use slean_base::random::Random;
use slean_base::record::{Id, Record};
use slean_base::sync::{Condvar, Mutex, OnceLock};
use slean_oracle::process::{self, Exit, Spec};
use slean_oracle::toolchain::clean_env;
use slean_pack::calls::Callers;
use slean_pack::changes::{self, Changed};
use std::collections::{BTreeMap, BTreeSet, BinaryHeap};
use std::path::{Path, PathBuf};
use std::time::Instant;

pub const USAGE: &str = "  skip-replay --workspace DIR [--toolchain DIR] [--builds N] [--edits N] [--seed N] [--jobs N] [--out DIR] [--blind]
              [--alone people|asked --times LOG [--names DIR] [--decide]]
      Whether a module that asked its imports for nothing that an edit adds is as it would be again (spec 043
      FR34). DIR is a project that `lake build` of the toolchain (default
      target/slean-toolchain) has built. Changes a proof, a statement or a definition in most of --edits (30) of its
      modules, takes one out or gives it another name, adds one to the others, runs every module above again and
      compares those that their records would have kept; so --builds (10) times. Leaves the project as it was,
      and what it wrote in --out (target/skip-replay).
      --alone: each of --edits edits by itself, and only what its records don't keep runs, as `lake build` would do it:
      what that saves of the modules' own times, which LOG has, the project's `lake build`, and why the others run.
      Edits as people make them, or by names that a module above asked for in vain (from DIR, another run's `before`).
      --decide: only asks the records, and runs nothing above. --blind: judges by empty records, so that it has to
      find modules kept wrongly.
";

/// A module of the project.
struct Module {
    name: Name,
    source: PathBuf,
    setup: PathBuf,
    /// The project's modules that it loads, by number.
    below: Vec<u32>,
    loads: FxHashSet<u32>,
    /// Those that load it.
    above: Vec<u32>,
    record: Record<Id>,
}

struct Project {
    root: PathBuf,
    /// Its modules' packs, and what they were before any edit.
    lib: PathBuf,
    first: PathBuf,
    lean: PathBuf,
    search: String,
    modules: Vec<Module>,
    /// Which modules have a name, by its hash; [`OTHERS`] for a package's or Lean's.
    has: FxHashMap<u64, Vec<u32>>,
    /// Which functions name which others in the project's code before any edit, once somebody asks; none where nobody can say.
    callers: OnceLock<Option<Callers>>,
    out: PathBuf,
    /// Where each module's names stand that it asked for in vain.
    asked: PathBuf,
    jobs: usize,
}

const OTHERS: u32 = u32::MAX;

/// How a module differs from what it was, by names; an error where it isn't by names alone.
pub(crate) type How = Result<Changed, String>;

pub(crate) fn at(p: &Path, e: impl std::fmt::Display) -> String {
    format!("{}: {e}", p.display())
}

pub fn run_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let known = [
        "workspace",
        "toolchain",
        "builds",
        "edits",
        "seed",
        "jobs",
        "out",
        "alone",
        "times",
        "names",
        "blind",
        "decide",
    ];
    let args = Args::parse(args, &known[..10])?;
    args.check(&known)?;
    let number = |name: &str, default: u64| -> Result<u64, String> {
        let given = args
            .value(name)
            .map(|v| v.parse().map_err(|e| format!("--{name}: {e}")));
        given.unwrap_or(Ok(default))
    };
    let dir = |name: &str| -> Result<Option<PathBuf>, String> {
        let given = args
            .value(name)
            .map(|v| std::path::absolute(v).map_err(|e| format!("{v}: {e}")));
        given.transpose()
    };
    let root = dir("workspace")?.ok_or("--workspace DIR: the project")?;
    let toolchain = dir("toolchain")?.unwrap_or_else(|| repo_root().join("target/slean-toolchain"));
    let out = dir("out")?.unwrap_or_else(|| repo_root().join("target/skip-replay"));
    let mut project = Project::open(&root, &toolchain, out, crate::util::jobs(&args, 1 << 30))?;
    let (builds, edits, seed) = (
        number("builds", 10)?,
        number("edits", 30)?,
        number("seed", 1)?,
    );
    if let Some(names) = dir("names")? {
        project.asked = names;
    }
    if let Some(kinds) = args.value("alone") {
        let times = dir("times")?.ok_or("--times LOG: what the project's `lake build` said")?;
        let people = match kinds {
            "people" => true,
            "asked" => false,
            _ => return Err(format!("--alone {kinds}: people, or asked")),
        };
        return project.alone(
            people,
            args.has("decide"),
            edits as usize,
            &mut Random::new(seed),
            &times,
        );
    }
    let mut all = Counts::default();
    project.runs_before_any_edit()?;
    if args.has("blind") {
        let forget = |m: &mut Module| m.record = Record::default();
        project.modules.iter_mut().for_each(forget);
    }
    for build in 0..builds {
        project.build(
            build,
            edits as usize,
            &mut Random::of_case(seed, build),
            &mut all,
        )?;
    }
    println!("skip-replay: {builds} builds: {}", all.line());
    for (why, n) in &all.why {
        println!("skip-replay:   ran again though it was the same, {n} times: {why}");
    }
    for (what, n) in &all.otherwise {
        println!("skip-replay:   not only by names, {n} times: {what}");
    }
    match all.wrong.is_empty() {
        true => Ok(()),
        false => Err(format!("KEPT WRONGLY:\n{}", all.wrong.join("\n"))),
    }
}

/// Whether each module of the project `root`, which `lake build` has built, is as it is when it runs alone, and asks
/// nothing there that its record from that build lacks.
pub(crate) fn as_when_alone(
    root: &Path,
    toolchain: &Path,
    out: PathBuf,
    jobs: usize,
) -> Result<(), String> {
    Project::open(root, toolchain, out, jobs)?.runs_before_any_edit()
}

/// What came of the modules above the edits.
#[derive(Default)]
struct Counts {
    edits: BTreeMap<&'static str, usize>,
    kept: usize,
    needed: usize,
    not_needed: usize,
    failed: usize,
    /// Kept, whose record isn't the one that it left alone before any edit.
    records: usize,
    wrong: Vec<String>,
    why: BTreeMap<String, usize>,
    /// The edits that did more than add, by what differs: every module above runs after one, so there's nothing to ask
    /// of it.
    otherwise: BTreeMap<String, usize>,
}

impl Counts {
    fn line(&self) -> String {
        format!(
            "edits {:?}; modules above: {} kept, rightly; {} KEPT WRONGLY; {} ran again and were to, {} of them no longer building; {} ran again and \
             needn't; {} kept ones have another record",
            self.edits,
            self.kept,
            self.wrong.len(),
            self.needed,
            self.failed,
            self.not_needed,
            self.records
        )
    }
}

/// An edit: what is added to which module, and where: after so many lines, or at the end; and which lines are gone.
struct Edit {
    kind: &'static str,
    module: u32,
    text: String,
    line: Option<usize>,
    /// How many lines before `line` the text takes the place of.
    gone: usize,
}

impl Edit {
    /// The text of the file `source` with it.
    fn of(&self, source: &Path) -> Result<String, String> {
        let source = std::fs::read_to_string(source).map_err(|e| at(source, e))?;
        let mut lines: Vec<&str> = source.lines().collect();
        let line = self.line.unwrap_or(lines.len());
        if self.gone > 0 {
            let its = (!self.text.is_empty()).then_some(self.text.as_str());
            lines.splice(line - self.gone..line, its);
            return Ok(lines.join("\n") + "\n");
        }
        // (behind a declaration there's an empty line already, and before it none)
        let its = match lines.get(line) {
            Some(l) if l.is_empty() => ["", self.text.as_str()],
            _ => [self.text.as_str(), ""],
        };
        lines.splice(line..line, its);
        Ok(lines.join("\n") + "\n")
    }
}

/// What came of the edits of one kind, each by itself.
#[derive(Default)]
struct Alone {
    edits: usize,
    /// After how many of them nothing above runs.
    nothing: usize,
    above: usize,
    ran: usize,
    /// The own times of the modules above, of those that run, and of the edited ones, in seconds.
    all: f64,
    runs: f64,
    own: f64,
    /// The longest chains of modules that wait for one another, the edited one first: of all that's above, and of what
    /// runs.
    chains: (f64, f64),
    /// Of each edit, which part of the time is saved, that of the edited module counted in.
    shares: Vec<f64>,
    /// Why modules run: how many, how many of them come out the same, and how many weren't run here, so that nobody
    /// knows.
    why: BTreeMap<String, (usize, usize, usize)>,
}

/// How Lean ends where it runs a program outside a command that catches its errors: a function of it has no code, or, in
/// slean, an import declares a name that the compiler gives one, too (DIFFERENCES.md).
const UNCAUGHT: &str = "uncaught exception of type lean::exception: ";

/// The text of the file `log`, or nothing.
fn text_of(log: &Path) -> String {
    let log = std::fs::read(log).unwrap_or_default();
    String::from_utf8_lossy(&log).into_owned()
}

/// What people add to a file.
const PEOPLES: [&str; 8] = [
    "a lemma at the end",
    "a lemma in the middle",
    "a definition at the end",
    "a definition in the middle",
    "a simp lemma",
    "an instance",
    "a lemma with `to_additive`",
    "a lemma with another attribute",
];

/// How people change what's in a file.
const CHANGES: [&str; 8] = [
    "a proof, once more",
    "a proof, once more",
    "a definition's body",
    "a definition's body",
    "a statement",
    "a declaration is gone",
    "another name",
    "a doc string",
];

/// A declaration of a file: what it is, the line behind it, its text up to its name, that, if it has one, and what
/// stands behind it.
struct Declaration {
    kind: &'static str,
    end: usize,
    /// How many lines it has.
    lines: usize,
    before: String,
    name: String,
    behind: String,
}

impl Declaration {
    fn is(&self, kind: &str) -> bool {
        self.kind == kind
    }

    /// Its text by the name `name`.
    fn called(&self, name: &str) -> String {
        format!("{}{name}{}", self.before, self.behind)
    }

    /// Its text with a change of the kind `kind`, one of [`CHANGES`], if it can have one: it says the same as before to a reader, and something else to
    /// Lean. Most of those above it still build.
    fn changed(&self, kind: &str, number: usize) -> Option<String> {
        let is_plain = self.is("lemma") || self.is("definition");
        if self.name.is_empty() || !is_plain {
            return None;
        }
        let (says, value) = self.behind.split_once(":=")?;
        match kind {
            "a proof, once more" if self.is("lemma") => {
                let value = value.trim();
                let is_by = value.starts_with("by");
                let is_whole = !value.contains("\ntermination_by") && !value.contains("\nwhere");
                (!is_by && is_whole)
                    .then(|| format!("{}{}{says}:= by exact ({value})", self.before, self.name))
            }
            "a definition's body" if self.is("definition") => {
                let is_one = !value.contains('\n') && !value.trim_start().starts_with("by");
                is_one.then(|| {
                    let value = value.trim();
                    format!("{}{}{says}:= id ({value})", self.before, self.name)
                })
            }
            // (one more hypothesis that nobody has to give)
            "a statement" if self.is("lemma") => Some(format!(
                "{}{} (slean_edit : Nat := {number}){}",
                self.before, self.name, self.behind
            )),
            "a declaration is gone" => Some(String::new()),
            "another name" => Some(self.called(&format!("{}_slean_{number}", self.name))),
            "a doc string" => {
                let (before, behind) = self.before.split_once("-/")?;
                Some(format!(
                    "{before} ({number}) -/{behind}{}{}",
                    self.name, self.behind
                ))
            }
            _ => None,
        }
    }

    /// Its text once more, as somebody writes one like it: by another name, if it has one.
    fn once_more(&self) -> String {
        match &self.name[..] {
            "" => self.called(""),
            name => self.called(&format!("{name}_slean_edit")),
        }
    }
}

/// The declarations of `source` that stand between empty lines, in order. (One with an empty line in it isn't taken
/// whole, and won't build.)
fn declarations(source: &str) -> Vec<Declaration> {
    let lines: Vec<&str> = source.lines().collect();
    let mut all = Vec::new();
    let mut i = 0;
    while i < lines.len() {
        let end = (i..lines.len())
            .find(|k| lines[*k].trim().is_empty())
            .unwrap_or(lines.len());
        all.extend(declaration(&lines[i..end], end));
        i = end + 1;
    }
    all
}

/// The declaration that the lines `lines` are, up to the line `end`, if they're one.
fn declaration(lines: &[&str], end: usize) -> Option<Declaration> {
    const WORDS: [(&str, &str); 4] = [
        ("theorem ", "lemma"),
        ("lemma ", "lemma"),
        ("def ", "definition"),
        ("instance ", "an instance"),
    ];
    let first = lines.first()?;
    // where the word stands that begins it, behind its doc string and attributes
    let found = lines.iter().enumerate().find_map(|(n, l)| {
        let mut rest = *l;
        if let Some(behind) = rest.strip_prefix("@[") {
            rest = behind.split_once("] ").map_or("", |(_, r)| r);
        }
        for word in ["public ", "protected ", "noncomputable "] {
            rest = rest.strip_prefix(word).unwrap_or(rest);
        }
        let (word, kind) = WORDS.iter().find(|(w, _)| rest.starts_with(w))?;
        Some((n, l.len() - rest.len() + word.len(), *kind))
    });
    let (n, at, kind) = found?;
    // (before it only what belongs to it, not the `namespace` or the `variable` that somebody put there)
    let is_its = |l: &&str| l.starts_with("/--") || l.starts_with("@[") || l.ends_with(" in");
    if first.starts_with("--") || n > 0 && !is_its(first) {
        return None;
    }
    let before = lines[..n].join("\n") + &lines[n][..at];
    let attributes = before.rsplit_once("-/").map_or(before.as_str(), |(_, a)| a);
    let has = |what: &str| attributes.contains(what);
    let kind = match (kind, has("@[")) {
        ("lemma", true) if has("simp") => "a simp lemma",
        ("lemma", true) if attributes.trim_start().starts_with("@[to_additive]") => {
            "a lemma with `to_additive`"
        }
        ("lemma", true) => "a lemma with another attribute",
        ("definition", true) => return None,
        _ => kind,
    };
    let line = lines[n];
    let name = line[at..]
        .split(|c: char| c.is_whitespace() || "({[:".contains(c))
        .next()?;
    let name = name.trim_end_matches('.');
    let is_named = !name.is_empty();
    if !is_named && kind != "an instance" {
        return None;
    }
    let above: String = lines[..n].iter().map(|l| format!("{l}\n")).collect();
    let behind: String = lines[n + 1..].iter().map(|l| format!("\n{l}")).collect();
    Some(Declaration {
        kind,
        end,
        lines: lines.len(),
        before: above + &line[..at],
        name: name.to_string(),
        behind: line[at + name.len()..].to_string() + &behind,
    })
}

/// How long each module took by itself, in seconds, as `lake build` says it in `log`.
fn times(log: &Path) -> Result<FxHashMap<String, f64>, String> {
    let text = std::fs::read_to_string(log).map_err(|e| at(log, e))?;
    let one = |l: &str| -> Option<(String, f64)> {
        let (name, rest) = l.split_once("] Built ")?.1.split_once(" (")?;
        let time = rest.strip_suffix(')')?;
        let seconds = match time.strip_suffix("ms") {
            Some(ms) => ms.parse::<f64>().ok()? / 1000.0,
            None => time.strip_suffix('s')?.parse().ok()?,
        };
        Some((name.to_string(), seconds))
    };
    Ok(text.lines().filter_map(one).collect())
}

/// What kind of reason `why` is: without the name that it's about, but with what differs.
fn cause(why: &str) -> String {
    let kinds = [
        "the name",
        "the function",
        "the namespace",
        "the place of",
        "two modules have",
    ];
    if let Some(kind) = kinds.into_iter().find(|k| why.starts_with(k)) {
        return format!("{kind} …");
    }
    // (a table and the name in it: the table; a declaration by itself: that it is one)
    match why.strip_prefix("not only by names: ") {
        Some(what) => match what.split_once(": ") {
            Some((table, _)) => format!("not only by names: {table}"),
            None if what.contains("Ext") || what.contains("Attr") => why.to_string(),
            None => "not only by names: a declaration".to_string(),
        },
        None => why.to_string(),
    }
}

/// The setup of each module of the project at `root` whose own pack is in `lib`, a file each, in `out`: `lake` says them all, as it has them for a build. (It leaves none there: spec 017
/// FR102.)
fn setups_of(root: &Path, lake: &Path, lib: &Path, out: &Path) -> Result<Vec<PathBuf>, String> {
    let mut packs = Vec::new();
    walk(lib, &mut packs);
    packs.retain(|p| Part::Slean.is(p));
    packs.sort();
    let named = |pack: &PathBuf| {
        let name = slean_base::modname::of_path(&pack.strip_prefix(lib).ok()?.with_extension(""));
        name.map(|name| format!("+{name}:setup"))
    };
    let targets: Vec<String> = packs.iter().filter_map(named).collect();
    let dir = out.with_extension("setups");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).map_err(|e| at(&dir, e))?;
    let mut setups = Vec::new();
    // (as many at once as a command may have)
    for (k, targets) in targets.chunks(2000).enumerate() {
        let (said, wrong) = (dir.join(format!("{k}.said")), dir.join(format!("{k}.err")));
        let asks = clean_env(Spec::new(lake, root)).env("SLEAN_CDN", "0");
        let asks = asks.args(["query", "--json", "--no-build"]).args(targets);
        let ends = process::run_split(&asks, &said, &wrong)?.exit;
        let text = text_of(&said);
        let all: Vec<&str> = text.lines().filter(|l| l.starts_with('{')).collect();
        if ends != Exit::Code(0) || all.len() != targets.len() {
            let all = all.len();
            return Err(at(
                &wrong,
                format!("{ends}, {all} setups of {}", targets.len()),
            ));
        }
        for (i, setup) in all.into_iter().enumerate() {
            let file = dir.join(format!("{k}-{i}.json"));
            std::fs::write(&file, setup).map_err(|e| at(&file, e))?;
            setups.push(file);
        }
    }
    Ok(setups)
}

impl Project {
    fn open(root: &Path, toolchain: &Path, out: PathBuf, jobs: usize) -> Result<Project, String> {
        let lib = root.join(".lake/build/lib/lean");
        let setups = setups_of(root, &toolchain.join("bin/lake"), &lib, &out)?;
        let read = |setup: &PathBuf| -> Result<(String, Vec<String>, PathBuf), String> {
            let text = std::fs::read(setup).map_err(|e| at(setup, e))?;
            let json: serde_json::Value =
                serde_json::from_slice(&text).map_err(|e| at(setup, e))?;
            let name = json["name"].as_str().ok_or_else(|| at(setup, "no name"))?;
            let below = json["importArts"]
                .as_object()
                .ok_or_else(|| at(setup, "no imports"))?;
            Ok((
                name.to_string(),
                below.keys().cloned().collect(),
                setup.clone(),
            ))
        };
        let read: Vec<_> = par_map(&setups, jobs, read)
            .into_iter()
            .collect::<Result<_, _>>()?;
        let ids: FxHashMap<&str, u32> = (read.iter().zip(0..))
            .map(|((name, ..), i)| (name.as_str(), i))
            .collect();
        let module =
            |(name, below, setup): &(String, Vec<String>, PathBuf)| -> Result<Module, String> {
                let below: Vec<u32> = below
                    .iter()
                    .filter_map(|m| ids.get(m.as_str()).copied())
                    .collect();
                let name: Name = names::printed(name).collect();
                let pack = slean_base::modname::path(&lib, &name, Part::Slean);
                let trace = Part::Trace.beside(&pack);
                let kept = slean_pack::lake_traces::kept_in(&pack, &trace);
                let asked = kept.and_then(|(_, kept)| kept.asked);
                Ok(Module {
                    source: root
                        .join(slean_base::modname::stem(&name))
                        .with_extension("lean"),
                    setup: setup.clone(),
                    record: asked.ok_or_else(|| at(&pack, "no record"))?.record,
                    above: Vec::new(),
                    loads: below.iter().copied().collect(),
                    name,
                    below,
                })
            };
        let mut modules: Vec<_> = par_map(&read, jobs, module)
            .into_iter()
            .collect::<Result<_, _>>()?;
        for i in 0..modules.len() {
            for b in modules[i].below.clone() {
                modules[b as usize].above.push(i as u32);
            }
        }
        let _ = std::fs::remove_dir_all(&out);
        std::fs::create_dir_all(&out).map_err(|e| at(&out, e))?;
        let env = clean_env(Spec::new(toolchain.join("bin/lake"), root)).env("SLEAN_CDN", "0");
        let (said, wrong) = (out.join("lean-path"), out.join("lean-path.err"));
        process::run_split(&env.args(["env", "printenv", "LEAN_PATH"]), &said, &wrong)?;
        let search = std::fs::read_to_string(&said)
            .map_err(|e| at(&said, e))?
            .trim()
            .to_string();
        if search.is_empty() {
            return Err(at(&said, "`lake env` says no LEAN_PATH"));
        }
        let mut project = Project {
            root: root.to_path_buf(),
            first: out.join("first"),
            asked: out.join("before"),
            lean: toolchain.join("bin/lean"),
            has: FxHashMap::default(),
            callers: OnceLock::new(),
            search,
            modules,
            lib,
            out,
            jobs,
        };
        project.names(toolchain)?;
        let nested = project.modules.iter().filter(|m| {
            let below: FxHashSet<u32> = m.below.iter().copied().collect();
            let all = |b: &u32| {
                project.modules[*b as usize]
                    .below
                    .iter()
                    .all(|x| below.contains(x))
            };
            m.below.iter().all(all)
        });
        println!(
            "skip-replay: {} modules, {} of which load all that their imports load; {} names",
            project.modules.len(),
            nested.count(),
            project.has.len()
        );
        Ok(project)
    }

    /// Reads which modules have which names: the project's, its packages' and Lean's.
    fn names(&mut self, toolchain: &Path) -> Result<(), String> {
        let own =
            |m: &Module| -> Result<Vec<Vec<u64>>, String> { names_in(&self.pack(&self.lib, m)) };
        let own = par_map(&self.modules, self.jobs, own);
        let dirs = self.search.split(':').map(PathBuf::from);
        let dirs = dirs.filter(|d| *d != self.lib);
        let dirs: Vec<PathBuf> = dirs.chain([toolchain.join("lib/lean")]).collect();
        let others = names_under(&dirs, self.jobs)?;
        let own = own.into_iter().collect::<Result<Vec<_>, _>>()?;
        let own = own
            .into_iter()
            .map(|its| its.into_iter().flatten().collect());
        let others = others.into_iter().map(|its: Vec<u64>| (OTHERS, its));
        for (i, all) in (0..).zip(own).chain(others) {
            for name in all {
                let has = self.has.entry(name).or_default();
                if !has.contains(&i) {
                    has.push(i);
                }
            }
        }
        Ok(())
    }

    /// The names that the module `m` had before any edit.
    fn names_of(&self, m: &Module) -> Result<FxHashSet<u64>, String> {
        let names = names_in(&self.pack(&self.first, m))?;
        Ok(names.into_iter().flatten().collect())
    }

    fn pack(&self, dir: &Path, m: &Module) -> PathBuf {
        slean_base::modname::path(dir, &m.name, Part::Slean)
    }

    /// Where the build `build` keeps what the module `m` said (`log`), or asked (`names`).
    fn kept(&self, build: &str, m: &Module, what: &str) -> PathBuf {
        self.out
            .join(build)
            .join(format!("{}.{what}", slean_base::modname::stem(&m.name)))
    }

    /// Runs the module `m` as Lake does, its pack put in the place of the one that's there: whether it builds.
    fn run(&self, build: &str, m: &Module, names: bool) -> Result<bool, String> {
        let (pack, log) = (self.pack(&self.lib, m), self.kept(build, m, "log"));
        self.lean(m, &m.source, &pack, &log, names)
    }

    /// A `lean` in the project's directory, with the variables that `lake` gives it.
    fn a_lean(&self) -> Spec {
        clean_env(Spec::new(&self.lean, &self.root))
            .env("LEAN_PATH", &self.search)
            .env("SLEAN_INTERNAL_C_IN_SLEAN", "1")
            .env("SLEAN_DEBUG", "asked")
            .env("LEAN_NUM_THREADS", "2")
            .env("CI", "1")
    }

    /// Runs the module `m` with the text `source`, into `pack`.
    fn lean(
        &self,
        m: &Module,
        source: &Path,
        pack: &Path,
        log: &Path,
        names: bool,
    ) -> Result<bool, String> {
        for file in [pack, log] {
            let dir = file.parent().ok_or("no directory")?;
            std::fs::create_dir_all(dir).map_err(|e| at(dir, e))?;
        }
        let mut spec = self
            .a_lean()
            .args([source.as_os_str(), "-o".as_ref(), pack.as_os_str()])
            .args(["-i".as_ref(), pack.with_extension("ilean").as_os_str()])
            .args(["-c".as_ref(), pack.with_extension("c").as_os_str()])
            .args(["--setup".as_ref(), m.setup.as_os_str(), "--json".as_ref()]);
        if names {
            let to = log.with_extension("names");
            let _ = std::fs::remove_file(&to);
            spec = spec.env("SLEAN_LOG", format!("asked={}", to.display()));
        }
        match process::run(&spec, log)?.exit {
            Exit::Code(0) => Ok(true),
            Exit::Code(1) => Ok(false),
            // (stock Lean does so, too, where an import has a name that the module's compiler gives a part of a macro)
            Exit::Signal(6) if text_of(log).contains(UNCAUGHT) => {
                let log = text_of(log);
                let why = log.split_once(UNCAUGHT).map_or("", |(_, why)| why);
                let why = why.lines().next().unwrap_or_default();
                println!(
                    "skip-replay:   {}: ended by an uncaught exception: {why}",
                    m.name
                );
                Ok(false)
            }
            exit => Err(at(&m.source, exit)),
        }
    }

    /// Runs `these`, each after those of them that it loads: which didn't build.
    fn run_all(&self, build: &str, these: &[u32], names: bool) -> Result<FxHashSet<u32>, String> {
        let is_one: FxHashSet<u32> = these.iter().copied().collect();
        let waits = |i: &u32| {
            self.modules[*i as usize]
                .below
                .iter()
                .filter(|b| is_one.contains(b))
                .count()
        };
        let mut waits: FxHashMap<u32, usize> = these.iter().map(|i| (*i, waits(i))).collect();
        let first = |i: u32| (self.modules[i as usize].above.len(), i);
        waits.retain(|_, n| *n > 0);
        let ready: BinaryHeap<_> = these
            .iter()
            .filter(|i| !waits.contains_key(i))
            .map(|i| first(*i))
            .collect();
        let state = Mutex::new((
            ready,
            waits,
            these.len(),
            FxHashSet::default(),
            None::<String>,
        ));
        let more = Condvar::new();
        let lock = || state.lock().unwrap_or_else(|e| e.into_inner());
        slean_base::sync::scope(|s| {
            for _ in 0..self.jobs.min(these.len()) {
                s.spawn(|| {
                    loop {
                        let mut now = lock();
                        let i = loop {
                            if now.2 == 0 || now.4.is_some() {
                                return;
                            }
                            match now.0.pop() {
                                Some((_, i)) => break i,
                                None => now = more.wait(now).unwrap_or_else(|e| e.into_inner()),
                            }
                        };
                        drop(now);
                        let m = &self.modules[i as usize];
                        let ran = self.run(build, m, names);
                        let mut now = lock();
                        now.2 -= 1;
                        match ran {
                            Ok(true) => {}
                            Ok(false) => _ = now.3.insert(i),
                            Err(e) => now.4 = Some(e),
                        }
                        for a in &m.above {
                            if let Some(n) = now.1.get_mut(a) {
                                *n -= 1;
                                if *n == 0 {
                                    now.1.remove(a);
                                    now.0.push(first(*a));
                                }
                            }
                        }
                        more.notify_all();
                    }
                });
            }
        });
        let (_, _, left, failed, wrong) = state.into_inner().unwrap_or_else(|e| e.into_inner());
        match wrong {
            Some(e) => Err(e),
            None if left > 0 => Err(format!("{left} modules never ran")),
            None => Ok(failed),
        }
    }

    /// Runs every module as it is, each in a `lean` of its own: what the edits' runs are compared with. (Which has to
    /// be what Lake built.)
    fn runs_before_any_edit(&self) -> Result<(), String> {
        let start = Instant::now();
        let all: Vec<u32> = (0..self.modules.len() as u32).collect();
        let copy = |m: &Module| {
            let (its, first) = (self.pack(&self.lib, m), self.pack(&self.first, m));
            copy_file(&its, &first)
        };
        par_map(&self.modules, self.jobs, copy)
            .into_iter()
            .collect::<Result<Vec<_>, _>>()?;
        let failed = self.run_all("before", &all, true)?;
        if let Some(i) = failed.iter().next() {
            let m = &self.modules[*i as usize];
            return Err(at(
                &self.kept("before", m, "log"),
                "it doesn't build as it is",
            ));
        }
        let differs = |m: &Module| self.differs(m, false);
        let differs = par_map(&self.modules, self.jobs, differs)
            .into_iter()
            .collect::<Result<Vec<_>, _>>()?;
        let differs: Vec<String> = differs.into_iter().flatten().collect();
        // (alone in its process a module finds nothing that another one's run has left: what it asks there, its record
        // from Lake's build has to have)
        let lacks = |m: &Module| -> Result<_, String> {
            let mut its = self.record(m)?;
            let first = self.pack(&self.first, m).with_extension("asked");
            for file in [self.kept("before", m, "asked"), first] {
                std::fs::write(&file, its.to_bytes()).map_err(|e| at(&file, e))?;
            }
            // (Lake leaves out the names that a package's pack has: whoever edits one of those runs all above anyway)
            let is_ours = |name: &u64| !self.has.get(name).is_some_and(|has| has.contains(&OTHERS));
            its.names.retain(is_ours);
            its.codes.retain(is_ours);
            let lacks = m.record.lacks(&its.in_short());
            Ok(lacks.map(|what| format!("{}: its record from Lake's build lacks {what}", m.name)))
        };
        let lacks = par_map(&self.modules, self.jobs, lacks)
            .into_iter()
            .collect::<Result<Vec<_>, _>>()?;
        let lacks: Vec<String> = lacks.into_iter().flatten().collect();
        println!(
            "skip-replay: every module as it is: {:.0} s; {} otherwise than in Lake's build, {} whose record lacks something",
            start.elapsed().as_secs_f64(),
            differs.len(),
            lacks.len()
        );
        let wrong: Vec<String> = differs.into_iter().chain(lacks).collect();
        match wrong.is_empty() {
            true => Ok(()),
            false => Err(wrong[..wrong.len().min(20)].join("\n")),
        }
    }

    /// The record that the module `m`'s last run left.
    fn record(&self, m: &Module) -> Result<Record, String> {
        let file = self.pack(&self.lib, m).with_extension("asked");
        let bytes = std::fs::read(&file).map_err(|e| at(&file, e))?;
        Record::from_bytes(&bytes).ok_or_else(|| at(&file, "no record"))
    }

    /// How the module `m`'s files, and what it said if `said`, differ from those before any edit.
    fn differs(&self, m: &Module, said: bool) -> Result<Option<String>, String> {
        let (old, new) = (self.pack(&self.first, m), self.pack(&self.lib, m));
        let id = |p: &Path| {
            slean_pack::install::open(p)
                .map(|p| p.content_id)
                .map_err(|e| at(p, format!("{e:?}")))
        };
        let mut how = Vec::new();
        if id(&old)? != id(&new)? {
            how.push(match compare(&old, &new)? {
                Err(what) => format!("what it has of {what}"),
                Ok(changed) => says(&changed),
            });
        }
        let ilean = |p: &Path| slean_pack::ilean::of_module_pack(p);
        if ilean(&old) != ilean(&new) {
            how.push("its .ilean".to_string());
        }
        if slean_pack::c_text::id(&old) != slean_pack::c_text::id(&new) {
            how.push("its C".to_string());
        }
        if said {
            let text = |build: &str| {
                let log = self.kept(build, m, "log");
                std::fs::read(&log).map_err(|e| at(&log, e))
            };
            if text("before")? != text("now")? {
                how.push("what it says".to_string());
            }
        }
        Ok((!how.is_empty()).then(|| format!("{}: {}", m.name, how.join(", "))))
    }

    /// Adds to some modules, runs all that's above, and asks of each what its record says.
    fn build(
        &self,
        build: u64,
        edits: usize,
        rnd: &mut Random,
        all: &mut Counts,
    ) -> Result<(), String> {
        let start = Instant::now();
        let now = self.out.join("now");
        let _ = std::fs::remove_dir_all(&now);
        let mut done: Vec<Edit> = Vec::new();
        let mut added = FxHashSet::default();
        // (an edit that its own module doesn't take, for a name that Lean keeps for itself say, is none: another in its
        // place)
        while done.len() < edits {
            let mut next = Vec::new();
            for _ in 0..edits - done.len() {
                let edit = self.edit(rnd, &mut added, &done, &next)?;
                next.push(edit);
            }
            next.iter().try_for_each(|e| self.write(e))?;
            let these: Vec<u32> = next.iter().map(|e| e.module).collect();
            let failed = self.run_all("tried", &these, false)?;
            for e in next {
                let m = &self.modules[e.module as usize];
                if failed.contains(&e.module) {
                    self.undo(e.module)?;
                } else if let Err(what) =
                    compare(&self.pack(&self.first, m), &self.pack(&self.lib, m))?
                {
                    let table = what.split(':').next().unwrap_or_default();
                    let table = if what.contains(':') {
                        table
                    } else {
                        "a declaration"
                    };
                    let kind = format!("{}, {table}", e.kind);
                    *all.otherwise.entry(kind).or_default() += 1;
                    self.undo(e.module)?;
                } else {
                    done.push(e);
                }
            }
        }
        let edited: FxHashSet<u32> = done.iter().map(|e| e.module).collect();
        let mut ran: FxHashSet<u32> = FxHashSet::default();
        let mut failed = FxHashSet::default();
        let mut changed: FxHashMap<u32, How> = FxHashMap::default();
        let mut next: FxHashSet<u32> = edited.clone();
        next.extend(edited.iter().flat_map(|e| &self.modules[*e as usize].above));
        // (one that loads a module which is another now needn't load the one that was edited)
        while !next.is_empty() {
            ran.extend(&next);
            let mut these: Vec<u32> = ran.iter().copied().collect();
            these.sort_unstable();
            let first = edited.iter().all(|e| next.contains(e));
            let again: Vec<u32> = match first {
                true => these.clone(),
                // those above the new ones, too: they ran before these were right
                false => {
                    let above = next.iter().flat_map(|i| &self.modules[*i as usize].above);
                    let above: FxHashSet<u32> =
                        above.copied().filter(|i| ran.contains(i)).collect();
                    let is_one = |i: &u32| next.contains(i) || above.contains(i);
                    these.iter().copied().filter(is_one).collect()
                }
            };
            for i in &again {
                failed.remove(i);
            }
            failed.extend(self.run_all("now", &again, false)?);
            let how = |i: &u32| -> Result<(u32, Option<How>), String> {
                let m = &self.modules[*i as usize];
                let how = compare(&self.pack(&self.first, m), &self.pack(&self.lib, m))?;
                let is_same = how == Ok(Changed::default());
                Ok((*i, (!is_same).then_some(how)))
            };
            for how in par_map(&again, self.jobs, how) {
                let (i, how) = how?;
                match how {
                    Some(how) => _ = changed.insert(i, how),
                    None => _ = changed.remove(&i),
                }
            }
            let above = changed
                .keys()
                .flat_map(|i| &self.modules[*i as usize].above);
            next = above.copied().filter(|i| !ran.contains(i)).collect();
        }
        let mut these: Vec<u32> = ran.into_iter().collect();
        these.sort_unstable();
        let mut counts = Counts::default();
        done.iter()
            .for_each(|e| *counts.edits.entry(e.kind).or_default() += 1);
        let above: Vec<u32> = these
            .iter()
            .copied()
            .filter(|i| !edited.contains(i))
            .collect();
        let given = self.a_lean();
        let judged = par_map(&above, self.jobs, |i| -> Result<_, String> {
            let m = &self.modules[*i as usize];
            let why = self.why_again(m, &changed).or_else(|| {
                let served = &crate::skip_cases::is_served;
                m.record
                    .moved(&self.root, &|name| given.variable(name), served)
            });
            let failed = failed.contains(i);
            let differs = match failed {
                true => Some(format!("{}: it no longer builds", m.name)),
                false => self.differs(m, true)?,
            };
            // (alone before and after the edit: the same questions, or its record isn't right for the next edit)
            let before = self.kept("before", m, "asked");
            let before = std::fs::read(&before).map_err(|e| at(&before, e))?;
            let record = !failed && self.record(m)?.to_bytes() != before;
            Ok((why, differs, failed, record))
        });
        for judged in judged {
            let (why, differs, failed, record) = judged?;
            match (why, differs) {
                (None, None) => {
                    counts.kept += 1;
                    counts.records += usize::from(record);
                }
                (None, Some(how)) => counts.wrong.push(format!("  build {build}: {how}")),
                (Some(_), Some(_)) => {
                    counts.needed += 1;
                    counts.failed += usize::from(failed);
                }
                (Some(why), None) => {
                    counts.not_needed += 1;
                    let kind = why.split(' ').take(3).collect::<Vec<_>>().join(" ");
                    let kind = kind
                        .split_once(':')
                        .map_or(kind.as_str(), |(k, _)| k)
                        .to_string();
                    *counts.why.entry(kind).or_default() += 1;
                }
            }
        }
        for e in &done {
            let m = &self.modules[e.module as usize];
            let how = match changed.get(&e.module) {
                Some(Ok(changed)) => says(changed),
                Some(Err(what)) => format!("not only by names: {what}"),
                None => "is as before".to_string(),
            };
            let line = e
                .line
                .map_or("at its end".to_string(), |l| format!("after line {l}"));
            println!(
                "skip-replay:   {} {}, {line}: {}; {how}; {} above",
                e.kind,
                m.name,
                e.text.trim(),
                m.above.len()
            );
        }
        println!(
            "skip-replay: build {build}, {:.0} s: {}",
            start.elapsed().as_secs_f64(),
            counts.line()
        );
        counts
            .wrong
            .iter()
            .for_each(|w| println!("KEPT WRONGLY{w}"));
        // (kept beside one another where something is wrong)
        if !counts.wrong.is_empty() {
            let keep = self.out.join(format!("wrong-{build}"));
            std::fs::rename(&now, &keep).map_err(|e| at(&keep, e))?;
        }
        par_map(&these, self.jobs, |i| self.undo(*i))
            .into_iter()
            .collect::<Result<Vec<_>, _>>()?;
        for (kind, n) in counts.edits {
            *all.edits.entry(kind).or_default() += n;
        }
        all.kept += counts.kept;
        all.needed += counts.needed;
        all.not_needed += counts.not_needed;
        all.failed += counts.failed;
        all.records += counts.records;
        all.wrong.extend(counts.wrong);
        for (why, n) in counts.why {
            *all.why.entry(why).or_default() += n;
        }
        Ok(())
    }

    /// Why the module `m` runs again after these have `changed`, if it does.
    fn why_again(&self, m: &Module, changed: &FxHashMap<u32, How>) -> Option<String> {
        let named: Vec<(u32, &How)> = match changed.len() < m.below.len() {
            true => {
                let loads = |(b, _): &(&u32, &How)| m.loads.contains(b);
                changed
                    .iter()
                    .filter(loads)
                    .map(|(b, how)| (*b, how))
                    .collect()
            }
            false => {
                let has_changed = |b: &u32| Some((*b, changed.get(b)?));
                m.below.iter().filter_map(has_changed).collect()
            }
        };
        let elsewhere = |name: u64, i: usize| {
            let has = self.has.get(&name).into_iter().flatten().copied();
            let mut has = has.filter(|b| *b == OTHERS || m.loads.contains(b) && *b != named[i].0);
            let is_new = |(k, (_, how)): (usize, &(u32, &How))| {
                k != i && how.as_ref().is_ok_and(|its| its.names.contains_key(&name))
            };
            has.next().is_some() || named.iter().enumerate().any(is_new)
        };
        let hash = |b: u32| self.modules[b as usize].name.lean_hash();
        let below = named.iter().map(|(b, how)| (hash(*b), how.as_ref()));
        // (by the code before the edit: a function whose code is as it was names the same)
        let comes_to = |given: &BTreeSet<Id>, changed: &_| {
            let callers = self.callers.get_or_init(|| {
                let calls = par_map(&self.modules, self.jobs, |m| {
                    calls_in(&self.pack(&self.first, m))
                });
                let mut all = Callers::default();
                calls
                    .iter()
                    .try_for_each(|its| Some(all.add(its.as_ref().ok()?)))?;
                Some(all)
            });
            let elsewhere = |f: u64| self.has.get(&f).is_some_and(|has| has.contains(&OTHERS));
            // (these are packages that nothing of the project's is below)
            let is_it = |f| given.contains(&Id::of(f)) || elsewhere(f);
            Some(callers.as_ref()?.back_from(changed, is_it).is_err())
        };
        changes::why_again(&m.record, below, elsewhere, comes_to)
    }

    /// Each edit by itself, as `lake build` would answer it.
    fn alone(
        &self,
        people: bool,
        decide: bool,
        edits: usize,
        rnd: &mut Random,
        log: &Path,
    ) -> Result<(), String> {
        let times = times(log)?;
        let time = |i: &u32| {
            times
                .get(&self.modules[*i as usize].name.to_string())
                .copied()
                .unwrap_or_default()
        };
        let copy = |m: &Module| {
            let (its, first) = (self.pack(&self.lib, m), self.pack(&self.first, m));
            copy_file(&its.with_extension("asked"), &first.with_extension("asked"))?;
            copy_file(&its, &first)
        };
        par_map(&self.modules, self.jobs, copy)
            .into_iter()
            .collect::<Result<Vec<_>, _>>()?;
        // the edited modules, all at once: each beside what's there, which none of them changes
        let mut added = FxHashSet::default();
        let mut taken: Vec<(Edit, PathBuf, How)> = Vec::new();
        let mut tried = 0;
        while taken.len() < edits {
            let mut next = Vec::new();
            while next.len() < (edits - taken.len()).min(200) {
                let edit = match people {
                    true => self.peoples(rnd, &mut added, &PEOPLES)?,
                    false => Some(self.edit(rnd, &mut added, &[], &next)?),
                };
                next.extend(edit);
            }
            let from = tried;
            tried += next.len();
            let numbered: Vec<(usize, Edit)> = (from..).zip(next).collect();
            let ran = par_map(
                &numbered,
                self.jobs,
                |(n, e)| -> Result<Option<(PathBuf, How)>, String> {
                    let m = &self.modules[e.module as usize];
                    let dir = self.out.join(format!("alone/{n}"));
                    let (source, pack) = (dir.join("M.lean"), dir.join("M.slean"));
                    std::fs::create_dir_all(&dir).map_err(|e| at(&dir, e))?;
                    std::fs::write(&source, e.of(&m.source)?).map_err(|e| at(&source, e))?;
                    if !self.lean(m, &source, &pack, &dir.join("M.log"), false)? {
                        return Ok(None);
                    }
                    let how = compare(&self.pack(&self.first, m), &pack)?;
                    Ok(Some((pack, how)))
                },
            );
            for ((_, e), ran) in numbered.into_iter().zip(ran) {
                if let Some((pack, how)) = ran? {
                    taken.push((e, pack, how));
                }
            }
        }
        println!("skip-replay: {} of {tried} edits build", taken.len());
        let mut kinds: BTreeMap<&str, Alone> = BTreeMap::new();
        for (e, pack, how) in taken {
            let m = &self.modules[e.module as usize];
            let otherwise = how.is_err();
            let said = match &how {
                Ok(changed) => says(changed),
                Err(what) => format!("not only by names: {what}"),
            };
            let mut changed: FxHashMap<u32, How> = [(e.module, how)].into_iter().collect();
            let mut ran: FxHashMap<u32, (String, Option<bool>)> = FxHashMap::default();
            if otherwise {
                // (all of them: nothing to ask, and nobody knows of which it was needed)
                ran.extend(m.above.iter().map(|i| (*i, (said.clone(), None))));
            } else {
                copy_file(&pack, &self.pack(&self.lib, m))?;
                loop {
                    let above = changed
                        .keys()
                        .flat_map(|i| &self.modules[*i as usize].above);
                    let above: FxHashSet<u32> = above
                        .copied()
                        .filter(|i| *i != e.module && !ran.contains_key(i))
                        .collect();
                    let above: Vec<u32> = above.into_iter().collect();
                    let why = par_map(&above, self.jobs, |i| {
                        self.why_again(&self.modules[*i as usize], &changed)
                    });
                    let next: Vec<(u32, String)> = above
                        .into_iter()
                        .zip(why)
                        .filter_map(|(i, why)| Some((i, why?)))
                        .collect();
                    if next.is_empty() {
                        break;
                    }
                    if decide {
                        ran.extend(next.into_iter().map(|(i, why)| (i, (why, None))));
                        break;
                    }
                    let these: FxHashSet<u32> = next.iter().map(|(i, _)| *i).collect();
                    // (those above that ran before one of these was right run once more)
                    let again = |i: &&u32| {
                        self.modules[**i as usize]
                            .below
                            .iter()
                            .any(|b| these.contains(b))
                    };
                    let mut run: Vec<u32> = ran.keys().filter(again).copied().collect();
                    ran.extend(next.into_iter().map(|(i, why)| (i, (why, None))));
                    run.extend(&these);
                    let failed = self.run_all("alone-above", &run, false)?;
                    for i in run {
                        let m = &self.modules[i as usize];
                        let how = match failed.contains(&i) {
                            true => Some(Err("it no longer builds".to_string())),
                            false => match self.differs(m, false)? {
                                Some(_) => Some(compare(
                                    &self.pack(&self.first, m),
                                    &self.pack(&self.lib, m),
                                )?),
                                None => None,
                            },
                        };
                        if let Some(ran) = ran.get_mut(&i) {
                            ran.1 = Some(how.is_some());
                        }
                        // (its `.ilean` or its C alone: nothing for those above)
                        match how.filter(|how| *how != Ok(Changed::default())) {
                            Some(how) => _ = changed.insert(i, how),
                            None => _ = changed.remove(&i),
                        }
                    }
                }
                for i in ran.keys().chain([&e.module]) {
                    self.undo(*i)?;
                }
            }
            let mut above: FxHashSet<u32> = m.above.iter().copied().collect();
            above.extend(ran.keys());
            let sum = |of: &mut dyn Iterator<Item = &u32>| of.map(time).sum::<f64>();
            let (all, runs) = (sum(&mut above.iter()), sum(&mut ran.keys()));
            let its = kinds.entry(e.kind).or_default();
            its.edits += 1;
            its.nothing += usize::from(ran.is_empty());
            its.above += above.len();
            its.ran += ran.len();
            its.all += all;
            its.runs += runs;
            its.own += time(&e.module);
            let own = time(&e.module);
            its.shares.push(1.0 - (own + runs) / (own + all).max(1e-9));
            let chain = |of: &FxHashSet<u32>| self.longest(of, &time);
            its.chains.0 += own + chain(&above);
            its.chains.1 += own + chain(&ran.keys().copied().collect());
            for (why, needed) in ran.values() {
                let its = its.why.entry(cause(why)).or_default();
                its.0 += 1;
                its.1 += usize::from(*needed == Some(false));
                its.2 += usize::from(needed.is_none());
            }
            println!(
                "skip-replay:   {} {}, {}: {}; {said}; {} above, {all:.0} s; {} run, {runs:.0} s",
                e.kind,
                m.name,
                e.line
                    .map_or("at its end".to_string(), |l| format!("after line {l}")),
                e.text.lines().next().unwrap_or_default(),
                above.len(),
                ran.len()
            );
        }
        for (kind, its) in &mut kinds {
            its.shares.sort_by(f64::total_cmp);
            println!(
                "skip-replay: {kind}: {} edits, after {} nothing above runs; {} modules above, {} run. Their own times and the edited ones': {:.0} s \
                 today, {:.0} s then: {:.1}% saved, in the middle edit {:.1}%, in the worst tenth {:.1}%. The longest chain, an edit: {:.1} s today, {:.1} s then",
                its.edits,
                its.nothing,
                its.above,
                its.ran,
                its.own + its.all,
                its.own + its.runs,
                100.0 * (1.0 - (its.own + its.runs) / (its.own + its.all).max(1e-9)),
                100.0 * its.shares[its.shares.len() / 2],
                100.0 * its.shares[its.shares.len() / 10],
                its.chains.0 / its.edits as f64,
                its.chains.1 / its.edits as f64
            );
            let mut why: Vec<_> = its.why.iter().collect();
            why.sort_by_key(|(_, (n, ..))| std::cmp::Reverse(*n));
            for (why, (n, same, unknown)) in why {
                let of_them = match unknown {
                    0 => format!("{same} of them come out the same"),
                    n => format!("{n} of them not run here: nobody knows which needn't"),
                };
                println!("skip-replay:     {n} run, {of_them}: {why}");
            }
        }
        Ok(())
    }

    /// How long the longest chain of `these` takes in which each module waits for the one before.
    fn longest(&self, these: &FxHashSet<u32>, time: &dyn Fn(&u32) -> f64) -> f64 {
        fn until(
            p: &Project,
            i: u32,
            these: &FxHashSet<u32>,
            time: &dyn Fn(&u32) -> f64,
            known: &mut FxHashMap<u32, f64>,
        ) -> f64 {
            if let Some(t) = known.get(&i) {
                return *t;
            }
            let below = p.modules[i as usize]
                .below
                .iter()
                .filter(|b| these.contains(b));
            let before = below.fold(0.0, |t, b| f64::max(t, until(p, *b, these, time, known)));
            known.insert(i, before + time(&i));
            before + time(&i)
        }
        let mut known = FxHashMap::default();
        these.iter().fold(0.0, |t, i| {
            f64::max(t, until(self, *i, these, time, &mut known))
        })
    }

    /// An edit as people make them: one of the file's own declarations once more, by another name, right behind it.
    /// `None` where the module that was picked has none of the kind that was.
    fn peoples(
        &self,
        rnd: &mut Random,
        added: &mut FxHashSet<String>,
        kinds: &[&'static str],
    ) -> Result<Option<Edit>, String> {
        let module = rnd.below(self.modules.len() as u32);
        let m = &self.modules[module as usize];
        let kind = *rnd.pick(kinds);
        if m.above.is_empty() {
            return Ok(None);
        }
        let source = std::fs::read_to_string(&m.source).map_err(|e| at(&m.source, e))?;
        let all = declarations(&source);
        let of_kind = |(n, d): &(usize, &Declaration)| {
            let is_last = n + 1 == all.len();
            match kind {
                "a lemma at the end" => d.is("lemma") && is_last,
                "a lemma in the middle" => d.is("lemma") && !is_last,
                "a definition at the end" => d.is("definition") && is_last,
                "a definition in the middle" => d.is("definition") && !is_last,
                kind => d.is(kind),
            }
        };
        let these: Vec<_> = all.iter().enumerate().filter(of_kind).collect();
        if these.is_empty() {
            return Ok(None);
        }
        let d = rnd.pick(&these).1;
        if !added.insert(format!("{module} {}", d.end)) {
            return Ok(None);
        }
        let (text, line) = (d.once_more(), Some(d.end));
        Ok(Some(Edit {
            kind,
            module,
            text,
            line,
            gone: 0,
        }))
    }

    /// An edit that changes one of the file's own declarations, as [`Declaration::changed`] says for `kind`. `None` where the module that was picked
    /// has none that can be changed so.
    fn changes(
        &self,
        rnd: &mut Random,
        added: &mut FxHashSet<String>,
        kind: &'static str,
    ) -> Result<Option<Edit>, String> {
        let module = rnd.below(self.modules.len() as u32);
        let m = &self.modules[module as usize];
        if m.above.is_empty() {
            return Ok(None);
        }
        let source = std::fs::read_to_string(&m.source).map_err(|e| at(&m.source, e))?;
        let number = added.len();
        let all = declarations(&source);
        let these: Vec<(&Declaration, String)> = (all.iter())
            .filter_map(|d| Some((d, d.changed(kind, number)?)))
            .collect();
        if these.is_empty() {
            return Ok(None);
        }
        let (d, text) = rnd.pick(&these);
        if !added.insert(format!("{module} {}", d.end)) {
            return Ok(None);
        }
        Ok(Some(Edit {
            kind,
            module,
            text: text.clone(),
            line: Some(d.end),
            gone: d.lines,
        }))
    }

    /// One edit more, of a module that `done` and `next` don't edit, with a name that nobody has.
    fn edit(
        &self,
        rnd: &mut Random,
        added: &mut FxHashSet<String>,
        done: &[Edit],
        next: &[Edit],
    ) -> Result<Edit, String> {
        loop {
            let is_edited = |m: u32| done.iter().chain(next).any(|e| e.module == m);
            // (most edits change something that's there)
            let kind = rnd.below(8);
            if kind > 1 {
                let edit = match kind {
                    2 => self.peoples(rnd, added, &PEOPLES[..4])?,
                    _ => {
                        let kind = *rnd.pick(&CHANGES);
                        self.changes(rnd, added, kind)?
                    }
                };
                match edit {
                    Some(e) if !is_edited(e.module) => return Ok(e),
                    _ => continue,
                }
            }
            let module = rnd.below(self.modules.len() as u32);
            let m = &self.modules[module as usize];
            if m.above.is_empty() || is_edited(module) {
                continue;
            }
            let who = &self.modules[*rnd.pick(&m.above) as usize];
            let log = self
                .asked
                .join(slean_base::modname::stem(&who.name))
                .with_extension("names");
            let text = std::fs::read_to_string(&log).map_err(|e| at(&log, e))?;
            let asked = |what: &str| -> Vec<&str> {
                text.lines()
                    .filter_map(|l| l.strip_prefix(what))
                    .filter(|n| is_writable(n))
                    .collect()
            };
            let is_there = |n: &str| {
                self.has
                    .contains_key(&names::printed(n).collect::<Name>().lean_hash())
            };
            let number = added.len();
            let (kind, name) = match rnd.below(16) {
                0 | 1 => ("plain", format!("slean_edit_{number}")),
                2..=5 => match &asked("space ")[..] {
                    [] => continue,
                    spaces => (
                        "a namespace",
                        format!("{}.slean_edit_{number}", rnd.pick(spaces)),
                    ),
                },
                kind => {
                    let its: FxHashSet<u64> = self.names_of(who)?;
                    let mut names = asked("name ");
                    let hash = |n: &str| names::printed(n).collect::<Name>().lean_hash();
                    let last = |n: &str| n.rsplit('.').next().unwrap_or_default().to_string();
                    names.retain(|n| match kind {
                        // `T.m`, which was found in a parent of `T`, or not at all
                        6..=8 => n
                            .rsplit_once('.')
                            .is_some_and(|(t, m)| is_there(t) && !is_a_helper(m)),
                        // a helper that the module above makes itself
                        9 | 10 => is_a_helper(&last(n)) && its.contains(&hash(n)),
                        11 | 12 => is_a_helper(&last(n)) && last(n) != "_sunfold",
                        _ => true,
                    });
                    let kind = match kind {
                        6..=8 => "asked for, of a type",
                        9 | 10 => "a helper's, that the module above makes",
                        11 | 12 => "asked for, a helper's",
                        _ => "asked for",
                    };
                    match &names[..] {
                        [] => continue,
                        names => (kind, rnd.pick(names).to_string()),
                    }
                }
            };
            let hash = names::printed(&name).collect::<Name>().lean_hash();
            let has = self.has.get(&hash).into_iter().flatten();
            let is_near = |b: &u32| *b == OTHERS || *b == module || m.below.contains(b);
            if has.copied().any(|b| is_near(&b)) || !added.insert(name.clone()) {
                continue;
            }
            let source = std::fs::read_to_string(&m.source).map_err(|e| at(&m.source, e))?;
            let public = if source.lines().any(|l| l.trim_end() == "module") {
                "public "
            } else {
                ""
            };
            // (most of them one of the file's own declarations by that name, right behind itself)
            let own = declarations(&source);
            let is_plain = |d: &&Declaration| d.is("lemma") || d.is("definition");
            let own: Vec<_> = own.iter().filter(is_plain).collect();
            let (text, line) = match rnd.below(6) {
                0 => (
                    format!("{public}theorem _root_.{name} : (1 : Nat) = 1 := rfl"),
                    None,
                ),
                1 => (
                    format!(
                        "{public}def _root_.{name} (n : Nat) : Nat := match n with | 0 => 1 | k + 1 => k + 7"
                    ),
                    None,
                ),
                _ if own.is_empty() => continue,
                _ => {
                    let d = rnd.pick(&own);
                    (d.called(&format!("_root_.{name}")), Some(d.end))
                }
            };
            return Ok(Edit {
                kind,
                module,
                text,
                line,
                gone: 0,
            });
        }
    }

    /// Writes the edited source, what it was beside the other files that are as before any edit.
    fn write(&self, e: &Edit) -> Result<(), String> {
        let m = &self.modules[e.module as usize];
        copy_file(&m.source, &self.kept("sources", m, "lean"))?;
        std::fs::write(&m.source, e.of(&m.source)?).map_err(|e| at(&m.source, e))
    }

    /// Puts the module `i`'s files, and its source, back to what they were before any edit.
    fn undo(&self, i: u32) -> Result<(), String> {
        let m = &self.modules[i as usize];
        let source = self.kept("sources", m, "lean");
        if source.exists() {
            copy_file(&source, &m.source)?;
            std::fs::remove_file(&source).map_err(|e| at(&source, e))?;
        }
        let (first, its) = (self.pack(&self.first, m), self.pack(&self.lib, m));
        copy_file(&first.with_extension("asked"), &its.with_extension("asked"))?;
        copy_file(&first, &its)
    }
}

/// The names that each module whose files lie under one of `dirs` says something of, a package's or Lean's.
pub(crate) fn names_under(dirs: &[PathBuf], jobs: usize) -> Result<Vec<Vec<u64>>, String> {
    let mut files = Vec::new();
    dirs.iter().for_each(|d| walk(d, &mut files));
    files.retain(|f| f.extension().is_some_and(|x| x == "olean" || x == "slean"));
    files.sort();
    files.dedup();
    let of = |f: &PathBuf| match f.extension().is_some_and(|x| x == "olean") {
        true => names_in_olean(f).map_err(|e| at(f, e)),
        false => names_in(f).map(|all| all.into_iter().flatten().collect()),
    };
    par_map(&files, jobs, of).into_iter().collect()
}

/// The names that the module says something of whose first file is `olean`, official Lean's.
fn names_in_olean(olean: &Path) -> Result<Vec<u64>, slean_pack::adapter::Error> {
    use slean_base::part::Part;
    let files = Part::LEVELS.map(|part| (part, part.beside(olean)));
    let there = files.iter().filter(|(_, file)| file.exists());
    let there: Vec<_> = there.map(|(part, file)| (*part, file.as_path())).collect();
    changes::names_in_files(&there)
}

/// How the pack `new` differs from `old`, of the same module.
pub(crate) fn compare(old: &Path, new: &Path) -> Result<How, String> {
    let open = |p: &Path| slean_pack::install::open(p).map_err(|e| at(p, format!("{e:?}")));
    changes::compare(&*open(old)?, &*open(new)?).map_err(|e| at(new, e))
}

/// Which functions name which others in the code that `pack` has ([`slean_pack::calls`]).
pub(crate) fn calls_in(pack: &Path) -> Result<Vec<(u64, u64)>, String> {
    let p = slean_pack::install::open(pack).map_err(|e| at(pack, format!("{e:?}")))?;
    slean_pack::calls::calls_in(&p).map_err(|e| at(pack, e))
}

/// The names that each module of `pack` says something of.
pub(crate) fn names_in(pack: &Path) -> Result<Vec<Vec<u64>>, String> {
    let p = slean_pack::install::open(pack).map_err(|e| at(pack, format!("{e:?}")))?;
    changes::names_in(&p).map_err(|e| at(pack, e))
}

/// Of how much a module says something else, for people.
fn says(changed: &Changed) -> String {
    let Changed { names, moved, .. } = changed;
    format!("{} names, {} moved", names.len(), moved.len())
}

/// `from` at `to`, a new file.
fn copy_file(from: &Path, to: &Path) -> Result<(), String> {
    if let Some(dir) = to.parent() {
        std::fs::create_dir_all(dir).map_err(|e| at(dir, e))?;
    }
    let _ = std::fs::remove_file(to);
    std::fs::copy(from, to).map(drop).map_err(|e| at(from, e))
}

/// Whether a source can declare the name printed so: one of the compiler's, or with macro scopes, or private to a
/// module, it can't.
fn is_writable(name: &str) -> bool {
    let parts: Vec<_> = names::printed(name).collect();
    let is_word = |p: &names::Part<'_>| {
        p.as_str()
            .is_some_and(|s| !s.is_empty() && !["_@", "_hyg", "_private", "_root_"].contains(&s))
    };
    !parts.is_empty()
        && parts.iter().all(is_word)
        && parts.iter().copied().collect::<Name>().to_string() == name
}

/// Whether a name that ends so is one that Lean gives a helper of a declaration.
fn is_a_helper(last: &str) -> bool {
    let numbered = |word: &str| {
        let number = last.strip_prefix(word);
        number.is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
    };
    [
        "match_", "_proof_", "_closed_", "_lam_", "eq_", "_simp_", "_aux_",
    ]
    .into_iter()
    .any(numbered)
        || [
            "eq_def",
            "induct",
            "congr_simp",
            "_boxed",
            "_redArg",
            "_unsafe_rec",
            "_sunfold",
            "_cstage1",
            "injEq",
            "sizeOf_spec",
        ]
        .contains(&last)
}
