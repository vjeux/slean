//! Rebuild scenarios (spec 040 FR93): a small Lake workspace built, edited, and built again, several
//! times in a row, by stock Lean and by slean, everything a user can see of it compared after
//! every build. Reusing what an earlier build or run made is only right when nothing it was made
//! from changed; a wrong reuse gives an old value, an old program or a missing error, and shows in
//! no test that builds once.
//!
//! A scenario is one text file (`tests/lean/adversarial/modules_lake/*.scenario`): a description, then
//! markers at the start of a line:
//!
//! - `--! file PATH`: the lines up to the next marker are PATH's text (before the first step, a file
//!   of the workspace; in a step, the file's new text);
//! - `--! files N PATH`: N files, PATH and the lines up to the next marker with each `#` replaced by the
//!   file's number, `00` to N − 1 (packages on either side of a size slean treats another way);
//! - `--! edit PATH: OLD ==> NEW`: OLD, which occurs exactly once in PATH, becomes NEW (`\n` is a line
//!   break);
//! - `--! delete PATH`;
//! - `--! step TITLE`: a step begins; its edits are made together, then everything is built and
//!   looked at again (a step without edits builds again what it built);
//! - `--! keep-times`: the step's edits leave the files' modification times as they were;
//! - `--! wait SECONDS`: the step's build waits that long after its edits: slean keeps a build's
//!   plan only when no file it read changed in its last two seconds (spec 031 FR108), so the others
//!   run without one;
//! - `--! fails`: the step's build fails (before the first step: the first one's); stock Lean's
//!   must, and no other step's may, so that a scenario tests what it says;
//! - `--! root DIR`: the directory of the workspace built (default: the scenario's own), for a
//!   workspace that requires a package beside it; in a step, the workspace built from that step
//!   on, for two checkouts that share a cache;
//! - `--! package DIR`, before the first step: DIR's files are a git repository of their own, which
//!   the workspace requires by the name DIR (`<dir>/DIR` in its lakefile is the repository). slean's side
//!   gets it prebuilt, from a mirror of its CDN made for the scenario (spec 035); a step's edits of
//!   `DIR/…` are made in the workspace's clone of it;
//! - `--! no-library MODULE`: no library of the workspace has the module since this step, whose file an earlier build
//!   left: slean's editor MUST refuse an import of it by name in this step, where stock Lean's reads that file (spec 031 FR138);
//! - `--! clean`: the step deletes the workspace's `.lake` before it builds;
//! - `--! toolchain stock`, `slean` or `other`: from this step on, that toolchain builds and looks at
//!   the workspace on slean's side (stock Lean's side is all stock), so that they take turns in one
//!   build directory with one Lake cache; `other` is slean holding modules the other way, as
//!   `.olean` files where the run has `.slean` files, and the reverse;
//! - `--! run PROGRAM ARGUMENTS`, before the first step: a command run after every build in the
//!   workspace (`lake`, `lean` and `leanc` are the side's, anything else a path), its output and
//!   exit code compared;
//! - `--! alone PATH`, before the first step: the module's text needs a process of its own in slean's
//!   `lake build` (spec 044 FR48 to FR50). Every other module's run MUST share the build's process: what
//!   one run leaves for the next is what these scenarios are about, and a module by itself finds nothing;
//! - `--! probe`: the lines up to the next marker are Lean commands run after every build, none of
//!   which stock Lean may refuse; its `import` lines are imported besides the workspace's modules;
//! - `--! refused`: the same for commands stock Lean refuses after some of the builds.
//!
//! After every build, a scenario looks at the build's messages and exit code; at the program's
//! output (`main`, when the workspace has a `Main.lean`); at the workspace's modules through the
//! *probe*, a file importing them all that prints every constant they hold, with its type and
//! value, and runs the scenario's own commands: by `lake env lean`, twice (slean's second run finds
//! what the first left in its caches), in the REPL (slean's; its messages are held to stock `lean`'s),
//! and in the editor (one language server for the whole scenario, and per workspace, the probe
//! opened again after each build); and, at the scenario's end, at what `leanchecker` says of them. The
//! workspace's own files
//! are open in that editor too, from the first build on: a step's edits are made there first, each
//! file's text changed under its worker, and what the editor then shows of the file is compared as
//! well. One that no later step edits is closed once it was shown: nothing is asked of it any more, and each
//! file that's open has a process of its own, which holds more than a GiB where it imports `Lean`.
//!
//! A build that fails leaves modules behind, some of them the versions before the edit, and stock
//! Lean's Lake removes those that no longer hold: after such a build, and once a module's file is
//! gone, each module there ever was is imported by a file of its own in all these ways instead. Every
//! module's files are compared too, as spec 040 FR58 compares them, after a build that fails as well.

use crate::corpus::{Ctx, Item, ItemResult, Mode, Status};
use crate::hash::H;
use crate::process::{self, Exit, Spec, Usage};
use crate::toolchain;
use serde::{Deserialize, Serialize};
use slean_base::part::Part;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::time::Duration;

/// How long one command of a scenario may take. (`leanchecker` of 64 modules at once with `SLEAN_DEBUG=recheck` takes 10 s, and
/// over 2 minutes beside the checks of a whole list.)
const STEP_TIMEOUT: Duration = Duration::from_secs(600);

/// What goes over a run's output before it's kept: this file and `normalize.rs`. Their text is part of a kept run's key, so that one written down in
/// another way is never compared with one of today's. (Dec 27, 2026: a number stood here, to be raised with each such change, and one didn't
/// raise it: a scenario was red wherever stock Lean's run was older than that.)
const WRITTEN_DOWN_BY: [&str; 2] = [include_str!("rebuilds.rs"), include_str!("normalize.rs")];

/// `text` with each of the directories `paths` as its word: under the path given, and under its real
/// one, which a program that asks where it is gets when a link leads there; in whatever way it's written ([`crate::normalize::spelled`]).
fn without_paths(text: &str, paths: &[(&Path, &str)]) -> String {
    let mut text = text.to_string();
    for &(path, word) in paths {
        for p in path.canonicalize().into_iter().chain([path.to_path_buf()]) {
            for written in crate::normalize::spelled(&p) {
                text = text.replace(&written, word);
            }
        }
    }
    text
}

/// Stock Lean's directory: a name as long as each form's of slean's ([`Form::directory`]), so that a
/// path written into a module file can be rewritten to the other side's.
const STOCK: &str = "stock";

/// How many modules [`Form::Many`] adds to the workspace.
const MORE_MODULES: usize = 70;

/// The most files a workspace may have for the editor to show them all.
const MOST_SHOWN: usize = 20;

/// The root of a workspace's program, which no library has.
const ROOT: &str = "Main";

/// Where those modules lie, in the library `Adv`: they import nothing, and nothing imports them.
const MORE: &str = "Adv/More";

/// The file with the commands that look at all modules, or at `module` alone.
fn probe_file(module: Option<&str>) -> String {
    module.map_or("Probe.lean".into(), |m| {
        format!("Probe_{}.lean", m.replace('.', "_"))
    })
}

/// The same commands as the REPL gets them.
fn request_file(module: Option<&str>) -> String {
    module.map_or("repl.in".into(), |m| format!("repl_{m}.in"))
}

/// This process's own directory (two oracles may run one scenario at once), a name of one length for
/// every process, for the same reason.
fn process_directory() -> String {
    format!("{:010}", std::process::id())
}

/// The threads each side's builds get: one slean worker then runs all of a scenario's modules.
const THREADS: &str = "4";

/// The threads of a command that looks at a build, half as long an import as with four.
const LOOK_THREADS: &str = "8";

/// How many commands of one side look at a build at once.
const AT_ONCE: usize = 6;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Scenario {
    /// The workspace's files before the first step.
    pub files: BTreeMap<String, String>,
    /// The commands run after every build.
    pub probe: String,
    /// More of them, which may be refused.
    pub refused: String,
    /// The directory of the workspace built first, relative to the scenario's.
    pub root: String,
    /// The directories that are git repositories of their own, by the name they are required by.
    pub packages: Vec<String>,
    /// Whether the first build fails.
    pub fails: bool,
    /// Whose turn the first build is on slean's side.
    pub first: Turn,
    /// The commands run after every build.
    pub runs: Vec<String>,
    /// The files of the modules that have a process of their own in slean's builds.
    pub alone: BTreeSet<String>,
    pub steps: Vec<Step>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Step {
    pub title: String,
    /// The new text of each file the step writes.
    pub writes: BTreeMap<String, String>,
    pub deletes: Vec<String>,
    /// The workspace built from this step on, when it changes.
    pub root: Option<String>,
    /// Whether the workspace's `.lake` is deleted first.
    pub clean: bool,
    pub keep_times: bool,
    /// Whether the step's build fails.
    pub fails: bool,
    /// The modules that no library has since this step, though an earlier build left their files.
    pub no_library: Vec<String>,
    /// Seconds between the step's edits and its build.
    pub wait: u64,
    /// Whose turn it is on slean's side from this step on, when it changes.
    pub turn: Option<Turn>,
}

/// What builds and looks at a workspace on slean's side.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Turn {
    #[default]
    Slean,
    Stock,
    /// slean, holding modules as `.olean` files where the run has `.slean` files, and the reverse.
    Other,
}

/// The lakefile of a workspace that brings none: a library of every module under `Adv`, and the
/// executable `main` when there is a `Main.lean`.
fn lakefile(files: &BTreeMap<String, String>, root: &str) -> String {
    let exe = files.contains_key(&at_root(root, "Main.lean"));
    let targets = if exe { "\"Adv\", \"main\"" } else { "\"Adv\"" };
    let mut s = format!(
        "name = \"adversarial\"\ndefaultTargets = [{targets}]\n\n[[lean_lib]]\nname = \"Adv\"\nglobs = [\"Adv.+\"]\n"
    );
    if exe {
        s.push_str("\n[[lean_exe]]\nname = \"main\"\nroot = \"Main\"\n");
    }
    s
}

fn at_root(root: &str, path: &str) -> String {
    if root.is_empty() {
        path.to_string()
    } else {
        format!("{root}/{path}")
    }
}

/// Where a step's edit of `path` is made: a package's file, in the clone the workspace `root` has of it.
fn place_of(packages: &[String], root: &str, path: &str) -> String {
    let cloned = packages.iter().any(|p| {
        path.strip_prefix(p.as_str())
            .is_some_and(|r| r.starts_with('/'))
    });
    match cloned {
        true => at_root(root, &format!(".lake/packages/{path}")),
        false => path.to_string(),
    }
}

/// The modules the workspace `root` sees of the scenario's files: those of its own and of every
/// package beside it, but not those of the scenario's other workspaces (`roots`). A module's name is
/// its file's path from the directory of its package (the nearest one above it that has a lakefile
/// or is a workspace, or the scenario's).
fn modules_of(
    files: &BTreeMap<String, String>,
    root: &str,
    roots: &BTreeSet<&str>,
) -> BTreeSet<String> {
    let package = |path: &str| -> usize {
        path.rmatch_indices('/')
            .map(|(i, _)| i)
            .find(|&i| {
                roots.contains(&path[..i])
                    || ["lakefile.toml", "lakefile.lean"]
                        .iter()
                        .any(|f| files.contains_key(&format!("{}/{f}", &path[..i])))
            })
            .map_or(0, |i| i + 1)
    };
    files
        .keys()
        .filter(|p| !p.ends_with("lakefile.lean"))
        .filter(|p| {
            let of = p[..package(p)].trim_end_matches('/');
            of == root || !roots.contains(of)
        })
        .filter_map(|p| Some(p[package(p)..].strip_suffix(".lean")?.replace('/', ".")))
        .collect()
}

impl Scenario {
    /// The workspaces its steps build, by their directories.
    fn roots(&self) -> BTreeSet<&str> {
        std::iter::once(self.root.as_str())
            .chain(self.steps.iter().filter_map(|s| s.root.as_deref()))
            .collect()
    }
}

/// Parses a scenario; an edit whose old text is not in its file exactly once is an error, and so is
/// a scenario without steps.
pub fn parse(text: &str) -> Result<Scenario, String> {
    let mut s = Scenario {
        files: BTreeMap::new(),
        probe: String::new(),
        refused: String::new(),
        root: String::new(),
        packages: vec![],
        fails: false,
        first: Turn::Slean,
        runs: vec![],
        alone: BTreeSet::new(),
        steps: vec![],
    };
    // The files' texts as the steps so far leave them.
    let mut now: BTreeMap<String, String> = BTreeMap::new();
    enum Into {
        Nowhere,
        File(String),
        Files(usize, String),
        Probe,
        Refused,
    }
    let mut into = Into::Nowhere;
    let mut body = String::new();
    let mut described = false;
    fn close(
        into: &mut Into,
        body: &mut String,
        s: &mut Scenario,
        now: &mut BTreeMap<String, String>,
    ) {
        let text = std::mem::take(body);
        match std::mem::replace(into, Into::Nowhere) {
            Into::Nowhere => {}
            Into::Probe => s.probe = text,
            Into::Refused => s.refused = text,
            Into::File(path) => write(path, text, s, now),
            Into::Files(n, path) => {
                for i in 0..n {
                    let i = format!("{i:02}");
                    write(path.replace('#', &i), text.replace('#', &i), s, now);
                }
            }
        }
    }
    fn write(path: String, text: String, s: &mut Scenario, now: &mut BTreeMap<String, String>) {
        now.insert(path.clone(), text.clone());
        match s.steps.last_mut() {
            Some(step) => step.writes.insert(path, text),
            None => s.files.insert(path, text),
        };
    }
    for line in text.split_inclusive('\n') {
        let Some(marker) = line.trim_end().strip_prefix("--! ") else {
            match into {
                Into::Nowhere if s.files.is_empty() && s.steps.is_empty() => {
                    described |= !line.trim().is_empty();
                }
                Into::Nowhere if line.trim().is_empty() => {}
                Into::Nowhere => return Err(format!("text outside a file: {}", line.trim_end())),
                _ => body.push_str(line),
            }
            continue;
        };
        close(&mut into, &mut body, &mut s, &mut now);
        let (word, rest) = marker.split_once(' ').unwrap_or((marker, ""));
        let step = |s: &mut Scenario| -> Result<usize, String> {
            s.steps
                .len()
                .checked_sub(1)
                .ok_or(format!("`{marker}` before the first step"))
        };
        match word {
            "file" if !rest.is_empty() => into = Into::File(rest.to_string()),
            "files" => {
                let (n, path) = rest
                    .split_once(' ')
                    .and_then(|(n, path)| Some((n.parse().ok()?, path)))
                    .filter(|(_, path)| path.contains('#'))
                    .ok_or(format!(
                        "`{marker}`: expected `files N PATH`, a `#` in PATH"
                    ))?;
                into = Into::Files(n, path.to_string());
            }
            "probe" => into = Into::Probe,
            "refused" => into = Into::Refused,
            "root" => match s.steps.last_mut() {
                Some(step) => step.root = Some(rest.to_string()),
                None => s.root = rest.to_string(),
            },
            "clean" => {
                let i = step(&mut s)?;
                s.steps[i].clean = true;
            }
            "step" => s.steps.push(Step {
                title: rest.to_string(),
                ..Step::default()
            }),
            "fails" => match s.steps.last_mut() {
                Some(step) => step.fails = true,
                None => s.fails = true,
            },
            "package" if s.steps.is_empty() && !rest.is_empty() => {
                s.packages.push(rest.to_string())
            }
            "run" if s.steps.is_empty() && !rest.is_empty() => s.runs.push(rest.to_string()),
            "alone" if s.steps.is_empty() && s.files.contains_key(rest) => {
                s.alone.insert(rest.to_string());
            }
            "toolchain" => {
                let turn = match rest {
                    "slean" => Turn::Slean,
                    "stock" => Turn::Stock,
                    "other" => Turn::Other,
                    _ => return Err(format!("`{marker}`: expected `stock`, `slean` or `other`")),
                };
                match s.steps.last_mut() {
                    Some(step) => step.turn = Some(turn),
                    None => s.first = turn,
                }
            }
            "wait" => {
                let i = step(&mut s)?;
                s.steps[i].wait = rest.parse().map_err(|e| format!("`{marker}`: {e}"))?;
            }
            "keep-times" => {
                let i = step(&mut s)?;
                s.steps[i].keep_times = true;
            }
            "no-library" if !rest.is_empty() => {
                let i = step(&mut s)?;
                s.steps[i].no_library.push(rest.to_string());
            }
            "delete" => {
                let i = step(&mut s)?;
                if now.remove(rest).is_none() {
                    return Err(format!("`{marker}`: there is no such file"));
                }
                s.steps[i].writes.remove(rest);
                s.steps[i].deletes.push(rest.to_string());
            }
            "edit" => {
                let i = step(&mut s)?;
                let (path, change) = rest
                    .split_once(": ")
                    .ok_or(format!("`{marker}`: expected `PATH: OLD ==> NEW`"))?;
                let (old, new) = change
                    .split_once(" ==> ")
                    .ok_or(format!("`{marker}`: expected `PATH: OLD ==> NEW`"))?;
                let (old, new) = (old.replace("\\n", "\n"), new.replace("\\n", "\n"));
                let text = now
                    .get(path)
                    .ok_or(format!("`{marker}`: there is no such file"))?;
                if text.matches(&old).count() != 1 {
                    return Err(format!(
                        "`{marker}`: the old text occurs {} times",
                        text.matches(&old).count()
                    ));
                }
                let text = text.replacen(&old, &new, 1);
                now.insert(path.to_string(), text.clone());
                s.steps[i].writes.insert(path.to_string(), text);
            }
            _ => return Err(format!("unknown marker `{marker}`")),
        }
    }
    close(&mut into, &mut body, &mut s, &mut now);
    if !described {
        return Err("a scenario begins with what it is about".into());
    }
    if s.files.is_empty() || s.steps.is_empty() {
        return Err("a scenario has files and steps".into());
    }
    Ok(s)
}

/// What the probe prints of every module of the workspace: each constant's kind, name, universe
/// parameters, type and value, as the module stores them.
const DUMP: &str = r#"
open Lean in
run_cmd do
  let env ← getEnv
  for (name, data) in env.header.moduleNames.zip env.header.moduleData do
    if [`Init, `Std, `Lean, `Lake].contains name.getRoot then continue
    let mut lines := #[m!"module {name}, imports {data.imports.map (·.module)}"]
    let mut sorted := data.constants.map fun c => (toString c.name, c)
    sorted := sorted.qsort fun a b => a.1 < b.1
    for (_, c) in sorted do
      let c := (env.find? c.name).getD c
      let kind := match c with
        | .defnInfo d =>
          let hints := match d.hints with | .opaque => "opaque" | .abbrev => "abbrev" | .regular h => s!"height {h}"
          let safety := match d.safety with | .safe => "safe" | .unsafe => "unsafe" | .partial => "partial"
          s!"def ({hints}, {safety})"
        | .axiomInfo _ => "axiom" | .thmInfo _ => "theorem" | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot"
        | .inductInfo _ => "inductive" | .ctorInfo _ => "constructor" | .recInfo _ => "recursor"
      let value := match c.value? (allowOpaque := true) with | some v => s!" := {v}" | none => ""
      lines := lines.push m!"{kind} {c.name}.{c.levelParams} : {toString c.type}{value}"
    logInfo (.joinSep lines.toList "\n")
"#;

/// What stands before the commands that may be refused ([`Scenario::refused`]).
const REFUSED: &str = "what follows may be refused:";

/// A file that imports `modules` and what the scenario's own commands import, then `DUMP`s them all
/// and runs those commands.
fn probe<'a>(modules: impl Iterator<Item = &'a str>, scenario: &Scenario) -> String {
    let (imports, commands): (Vec<&str>, Vec<&str>) = scenario
        .probe
        .split_inclusive('\n')
        .partition(|l| l.starts_with("import "));
    let mut s = String::from("import Lean\n");
    s.extend(modules.map(|m| format!("import {m}\n")));
    s.extend(imports);
    s.push_str(DUMP);
    s.extend(commands);
    if !scenario.refused.is_empty() {
        s.push_str(&format!(
            "run_cmd Lean.logInfo \"{REFUSED}\"\n{}",
            scenario.refused
        ));
    }
    s
}

/// What one side shows after a build.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Seen {
    /// Exit code and messages of each thing looked at, by its name: `build`, `program`, `lean`,
    /// `lean again`, `repl`, `leanchecker`, `editor`, and `editor PATH` for each file the step edits.
    pub views: BTreeMap<String, String>,
    /// The files of every module, by name: the hash of what each holds.
    pub files: BTreeMap<String, String>,
    /// The files of the modules that slean's build ran in a process of their own, each with why.
    #[serde(default)]
    pub alone: BTreeMap<String, String>,
    /// Whether a limit cut something short, or stock Lean's checker crashed each time it was asked: such a
    /// run is not kept.
    #[serde(default)]
    pub limited: bool,
}

impl Seen {
    fn see(&mut self, view: &str, exit: Option<Exit>, text: String) {
        let text = match exit {
            Some(e) => format!("{e}\n{text}"),
            None => text,
        };
        self.limited |= exit.is_some_and(|e| e.limit());
        self.views.insert(view.to_string(), text);
    }

    /// Everything that `looks` see, [`AT_ONCE`] of them at a time, beside what `also` does on this thread. A look is one
    /// command, or some of which each needs the one before; each reads the build and changes nothing of it.
    fn see_all(
        &mut self,
        looks: Vec<Look<'_>>,
        also: impl FnOnce() -> Result<Vec<Shown>, String>,
    ) -> Result<(), String> {
        let looks = std::sync::Mutex::new(looks.into_iter());
        let next = || looks.lock().unwrap().next();
        let all = slean_base::sync::scope(|s| {
            let threads: Vec<_> = (0..AT_ONCE)
                .map(|_| {
                    s.spawn(|| {
                        let mut shown = vec![];
                        while let Some(look) = next() {
                            shown.extend(look()?);
                        }
                        Ok(shown)
                    })
                })
                .collect();
            let mut all = vec![also()];
            all.extend(threads.into_iter().map(|t| t.join().unwrap()));
            all
        });
        for (view, exit, text) in all.into_iter().collect::<Result<Vec<_>, _>>()?.concat() {
            // (stock Lean's checker crashed each time it was asked)
            let crashed = matches!(exit, Some(Exit::Signal(_)));
            self.limited |= crashed && view.starts_with(STOCKS_CHECKER);
            self.see(&view, exit, text);
        }
        Ok(())
    }
}

/// Whether one of the `steps` gives the file `path` another text before it's deleted, if ever.
fn is_edited(steps: &[Step], path: &str) -> bool {
    let of = |step: &Step| {
        let writes = step.writes.iter().any(|(p, _)| p == path);
        (writes || step.deletes.iter().any(|p| p == path)).then_some(writes)
    };
    steps.iter().find_map(of).unwrap_or(false)
}

/// How the views of stock Lean's checker begin.
const STOCKS_CHECKER: &str = "stock leanchecker";

/// One thing seen: its view's name, its command's exit and what it says.
type Shown = (String, Option<Exit>, String);

type Look<'a> = Box<dyn FnOnce() -> Result<Vec<Shown>, String> + Send + 'a>;

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct RebuildRun {
    /// One per build: the first, then each step's.
    pub steps: Vec<Seen>,
    pub usage: Usage,
}

/// How slean's side holds modules.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Form {
    /// `.slean` files, slean's default.
    Pack,
    /// `.olean` files, as stock Lean's (`SLEAN_PACK=0`).
    Olean,
    /// `.slean` files, with [`MORE_MODULES`] modules more: the build then gathers the package's
    /// modules into one file, and an edited module's own file lies over it.
    Many,
    /// `.slean` files, every proof kept and every function compiled as soon as it has run
    /// ([`EAGER`]): by default slean keeps a proof that took 5 ms or more, and compiles a function
    /// that ran 1536 times.
    Eager,
}

/// [`Form::Eager`]'s `SLEAN_TUNE`.
const EAGER: &str = "proof-cache-min-ms=0,jit-threshold=1,jit-tier2=1";

impl Form {
    pub fn name(self) -> &'static str {
        match self {
            Form::Pack => ".slean",
            Form::Olean => ".olean",
            Form::Many => ".slean, 70 modules more",
            Form::Eager => ".slean, every proof and compiled function kept",
        }
    }

    fn directory(self) -> &'static str {
        match self {
            Form::Pack => "slean",
            Form::Olean => "olean",
            Form::Many => "many0",
            Form::Eager => "eager",
        }
    }
}

#[derive(Clone, Debug)]
pub struct RebuildTask {
    pub file: PathBuf,
    pub form: Form,
}

/// One side of a scenario: its `bin`, and how a command of its runs.
struct Side<'a> {
    ctx: &'a Ctx,
    bin: PathBuf,
    slean: bool,
    form: Form,
    /// The scenario's copy and its caches.
    dir: PathBuf,
    cache: PathBuf,
    logs: PathBuf,
    /// The channel prebuilt packages come from (`SLEAN_CDN`), when the scenario has any.
    cdn: Option<String>,
}

impl Side<'_> {
    /// This side with stock Lean's toolchain, in the same directories.
    fn with_stock(&self) -> Result<Side<'_>, String> {
        let bin = crate::corpus::cmd_side(self.ctx, false)?.0;
        Ok(self.with(bin, false, self.form))
    }

    /// This side with another toolchain or form, in the same directories.
    fn with(&self, bin: PathBuf, slean: bool, form: Form) -> Side<'_> {
        Side {
            ctx: self.ctx,
            bin,
            slean,
            form,
            dir: self.dir.clone(),
            cache: self.cache.clone(),
            logs: self.logs.clone(),
            cdn: slean.then(|| self.cdn.clone()).flatten(),
        }
    }

    /// `program args` in the workspace `root`, with this side's environment.
    fn spec(&self, root: &Path, program: PathBuf, args: &[&str]) -> Spec {
        let spec = toolchain::clean_env(Spec::new(program, root))
            .args(args)
            .env("PATH", toolchain::path_with(&self.bin))
            .timeout(STEP_TIMEOUT);
        let spec = match (&self.ctx.slean, self.slean) {
            (Some(sl), true) => {
                let form: &[(&str, &str)] = match self.form {
                    Form::Pack | Form::Many => &[],
                    Form::Olean => &[("SLEAN_PACK", "0")],
                    Form::Eager => &[("SLEAN_TUNE", EAGER)],
                };
                // A user's defaults: the caches the oracle turns off elsewhere are what is tested.
                sl.apply_with(spec, form)
                    .env_remove("SLEAN_PROOF_CACHE")
                    .env("SLEAN_CDN", self.cdn.as_deref().unwrap_or("0"))
            }
            _ => spec,
        };
        // Lake's artifact cache too, which it keeps in elan's directory when `ELAN_HOME` is set:
        // what one side or one run saved there would be another's outputs.
        spec.env("XDG_CACHE_HOME", &self.cache)
            .env("LAKE_CACHE_DIR", self.cache.join("lake"))
            .env("LEAN_NUM_THREADS", THREADS)
    }

    /// [`Side::spec`] of a command that only looks at what was built.
    fn looking(&self, root: &Path, program: PathBuf, args: &[&str]) -> Spec {
        self.spec(root, program, args)
            .env("LEAN_NUM_THREADS", LOOK_THREADS)
    }

    /// A command's exit and output, the side's paths removed.
    fn run(&self, what: &str, spec: &Spec) -> Result<(Exit, String), String> {
        let log = self.logs.join(format!("{what}.log"));
        let o = process::run(spec, &log)?;
        let text =
            String::from_utf8_lossy(&std::fs::read(&log).map_err(|e| e.to_string())?).into_owned();
        Ok((o.exit, self.without_paths(&text)))
    }

    fn without_paths(&self, text: &str) -> String {
        let toolchain = self.bin.parent().unwrap_or(&self.bin);
        without_paths(text, &[(&self.dir, "<dir>"), (toolchain, "<toolchain>")])
    }

    /// Everything looked at after a build of the workspace `root`: `modules` are those there are and
    /// ever were, `editors` the servers open so far, by workspace (none for a scenario whose
    /// toolchains take turns).
    fn look(
        &self,
        n: usize,
        files: &BTreeMap<String, String>,
        modules: &BTreeSet<String>,
        root: &str,
        scenario: &Scenario,
        mut editors: Option<&mut BTreeMap<String, Editor>>,
    ) -> Result<Seen, String> {
        let at = if root.is_empty() {
            self.dir.clone()
        } else {
            self.dir.join(root)
        };
        let mut seen = Seen::default();
        let own = self.logs.join(format!("{n}-own-process"));
        let _ = std::fs::remove_file(&own);
        let mut build = self.spec(&at, self.bin.join("lake"), &["build"]);
        if self.slean {
            build = build.env("SLEAN_LOG", format!("own-process={}", own.display()));
        }
        let (built, out) = self.run(&format!("{n}-build"), &build)?;
        seen.see("build", Some(built), build_messages(&out));
        for line in std::fs::read_to_string(&own).unwrap_or_default().lines() {
            let (file, why) = line.split_once(": ").unwrap_or((line, ""));
            seen.alone
                .insert(in_scenario(&self.without_paths(file)), why.to_string());
        }
        let built = built == Exit::Code(0);
        if files.contains_key(&at_root(root, "Main.lean")) {
            // A build that fails leaves the program of the one before.
            let exe = at.join(".lake/build/bin/main");
            if exe.is_file() {
                let (exit, out) = self.run(&format!("{n}-main"), &self.spec(&at, exe, &[]))?;
                seen.see("program", Some(exit), out);
            } else {
                seen.see("program", None, "none".into());
            }
        }
        for (i, line) in scenario.runs.iter().enumerate().filter(|_| built) {
            let words: Vec<&str> = line.split_whitespace().collect();
            let program = match words[0] {
                tool @ ("lake" | "lean" | "leanc") => self.bin.join(tool),
                path => at.join(path),
            };
            // A program linked against a package's shared library finds the runtime's there.
            let libraries = self.bin.join("../lib/lean");
            let spec = self
                .spec(&at, program, &words[1..])
                .env("LD_LIBRARY_PATH", &libraries);
            let (exit, out) = self.run(&format!("{n}-run{i}"), &spec)?;
            let out = match words[0] {
                "lake" => build_messages(&out),
                _ => out,
            };
            seen.see(line, Some(exit), out);
        }
        if let Some(editors) = editors.as_deref_mut()
            && !editors.contains_key(root)
        {
            let server = Editor::start(&self.looking(&at, self.bin.join("lake"), &["serve"]))?;
            editors.insert(root.to_string(), server);
        }
        let mut editor = editors.and_then(|e| e.get_mut(root));
        let there = modules_of(files, root, &scenario.roots());
        // What commands see, and which files the editor opens for what view, and whether they stay open.
        let mut looks: Vec<Look<'_>> = vec![];
        let mut opened: Vec<(String, PathBuf, String, bool)> = vec![];
        if built {
            let own = |p: &'_ String| {
                let module = p.strip_prefix(&at_root(root, ""))?.strip_suffix(".lean")?;
                module.starts_with("Adv/").then(|| module.replace('/', "."))
            };
            let own: Vec<String> = files.keys().filter_map(own).collect();
            let text = probe(own.iter().map(String::as_str), scenario);
            looks.extend(self.show(n, &at, None, &text)?);
            opened.push(("editor".into(), at.join("Probe.lean"), text, true));
            // The workspace's own files the editor has not shown yet (of a large one, none: a server
            // of its own for each is what a user never has).
            let shown = files.len() <= MOST_SHOWN;
            for (path, text) in files.iter().filter(|_| shown) {
                let own = path.strip_prefix(&at_root(root, "")).unwrap_or_default();
                if own.ends_with(".lean")
                    && own != "lakefile.lean"
                    && editor.as_ref().is_some_and(|e| !e.has_shown(&at.join(own)))
                {
                    let view = format!("editor {own}");
                    let stays = is_edited(&scenario.steps[n..], path);
                    opened.push((view, at.join(own), text.clone(), stays));
                }
            }
        }
        let alone: Vec<&str> = modules
            .iter()
            .filter(|m| !built || !there.contains(*m))
            .map(String::as_str)
            .collect();
        // One module by itself: what the commands import besides may be another version of it.
        let alone_scenario = Scenario {
            probe: scenario
                .probe
                .split_inclusive('\n')
                .filter(|l| !l.starts_with("import "))
                .collect(),
            ..scenario.clone()
        };
        for module in &alone {
            let text = probe(std::iter::once(*module), &alone_scenario);
            looks.extend(self.show(n, &at, Some(module), &text)?);
            let view = format!("editor of `import {module}`");
            opened.push((view, at.join(probe_file(Some(module))), text, false));
        }
        // The modules that `leanchecker` is asked of: at the scenario's end all there are, and after a build that
        // failed all there ever were.
        let last = n == scenario.steps.len();
        let checked: Vec<&str> = match (built, last) {
            (true, true) => there
                .iter()
                .map(String::as_str)
                .chain(alone.clone())
                .collect(),
            (true, false) => vec![],
            (false, _) => alone.clone(),
        };
        let paths = self.module_paths(n, &at, &checked)?;
        for module in &checked {
            looks.push(self.check(n, &at, module, paths.as_deref()));
        }
        let editing = || -> Result<Vec<Shown>, String> {
            let mut shown = vec![];
            for (view, file, text, stays) in &opened {
                if let Some(editor) = editor.as_deref_mut() {
                    let says = self.without_paths(&editor.open(file, text)?);
                    // (A worker for each of them held memory until the end.)
                    if !stays {
                        editor.close(file)?;
                    }
                    shown.push((view.clone(), None, says));
                }
            }
            Ok(shown)
        };
        // Beside the commands only where everything is built: a file that is opened builds what it imports.
        let (beside, after) = match built {
            true => (Some(editing), None),
            false => (None, Some(editing)),
        };
        seen.see_all(looks, || beside.map_or(Ok(vec![]), |mut f| f()))?;
        // Of each module there is something to check, or both sides say alike that there is none.
        if built && last && !self.slean {
            let nothing = |m: &&String| {
                let view = seen.views.get(&format!("leanchecker of `import {m}`"));
                view.is_some_and(|v| v.contains("Could not find any oleans for"))
            };
            if let Some(m) = there.iter().find(nothing) {
                return Err(format!(
                    "the scenario is wrong: no build made its module {m}"
                ));
            }
        }
        let together = self.check_together(&seen, n, &at, &checked);
        seen.see_all(vec![together], || after.map_or(Ok(vec![]), |mut f| f()))?;
        for module in &alone {
            for file in [probe_file(Some(module)), request_file(Some(module))] {
                let _ = std::fs::remove_file(at.join(file));
            }
        }
        // A module's files name their own directory (a linter's log, for one): each side's are read
        // as if every run built in one place.
        let own = self.dir.to_string_lossy().into_owned();
        let theirs = as_of_one_place(&own, self.form.directory());
        let modules: BTreeSet<String> = modules.iter().map(|m| m.replace('.', "/")).collect();
        let packages = scenario
            .packages
            .iter()
            .map(|p| (format!("{p}/"), format!(".lake/packages/{p}/")));
        for (prefix, package) in std::iter::once(Default::default()).chain(packages) {
            let lib = at.join(format!("{package}.lake/build/lib/lean"));
            // A package that came prebuilt is held in one file, an edited module's own over it:
            // each is taken out of either.
            let gathered = lib.join(slean_pack::cdn::install::PACK_FILE).is_file();
            let from = if gathered {
                let parts = self.dir.join(format!("../parts-{n}/{prefix}"));
                for module in &modules {
                    hold_out(&lib, module, &parts)?;
                }
                parts
            } else {
                lib
            };
            let files = crate::corpus::collect_artifacts(
                &from,
                &crate::corpus::Written::new(),
                "",
                Some((own.as_bytes(), theirs.as_bytes())),
            );
            // The files of modules that are not the scenario's are no part of it.
            seen.files.extend(files.into_iter().filter_map(|(f, hash)| {
                let dot = f.rfind('/').map_or(0, |i| i + 1);
                let end = f[dot..].find('.').map_or(f.len(), |i| dot + i);
                modules
                    .contains(&f[..end])
                    .then(|| (format!("{prefix}{f}"), hash))
            }));
        }
        Ok(seen)
    }

    /// What `text`, a file in the workspace `at`, gives by every way there is to run it but the editor: of all modules,
    /// or of `module` alone, which the views' names then say.
    fn show<'a>(
        &'a self,
        n: usize,
        at: &'a Path,
        module: Option<&str>,
        text: &str,
    ) -> Result<Vec<Look<'a>>, String> {
        let of = module.map_or(String::new(), |m| format!(" of `import {m}`"));
        let log = module.map_or(String::new(), |m| format!("-import-{m}"));
        let file = probe_file(module);
        std::fs::write(at.join(&file), text).map_err(|e| e.to_string())?;
        let lake = self.bin.join("lake");
        let lean = self.looking(at, lake.clone(), &["env", "lean", "--json", &file]);
        // (All modules' file is run a second time, when the first run has left what it leaves in slean's caches.)
        let again = self.slean && module.is_none();
        let (name, logged) = (format!("lean{of}"), log.clone());
        let mut looks: Vec<Look<'a>> = vec![Box::new(move || {
            let (exit, out) = self.run(&format!("{n}-lean{logged}"), &lean)?;
            let mut shown = vec![(name, Some(exit), json_messages(&out))];
            if again {
                let (exit, out) = self.run(&format!("{n}-lean-again"), &lean)?;
                shown.push(("lean again".into(), Some(exit), json_messages(&out)));
            }
            Ok(shown)
        })];
        if self.slean {
            let request = at.join(request_file(module));
            let command = serde_json::json!({ "cmd": text });
            std::fs::write(&request, format!("{command}\n\n")).map_err(|e| e.to_string())?;
            // (by its own program, as harnesses start it: `lean repl` compiles a file called `repl`, where there is one)
            let program = self.bin.join("repl").to_string_lossy().into_owned();
            let mut repl = self.looking(at, lake, &["env", &program]);
            repl.stdin = Some(request);
            looks.push(Box::new(move || {
                let (exit, out) = self.run(&format!("{n}-repl{log}"), &repl)?;
                let exit = (exit != Exit::Code(0)).then_some(exit);
                Ok(vec![(format!("repl{of}"), exit, repl_messages(&out))])
            }));
        }
        Ok(looks)
    }

    /// Where the modules of the workspace `at` are, for stock Lean's checker on slean's `.olean` files.
    fn module_paths(
        &self,
        n: usize,
        at: &Path,
        checked: &[&str],
    ) -> Result<Option<String>, String> {
        if !self.slean || self.form != Form::Olean || checked.is_empty() {
            return Ok(None);
        }
        let lake = self.bin.join("lake");
        let spec = self.looking(at, lake, &["env", "printenv", "LEAN_PATH"]);
        let (exit, out) = self.run(&format!("{n}-path"), &spec)?;
        // (Lake can say something before it runs the command, or not run it.)
        let path = out.trim_end().lines().last().unwrap_or_default();
        let path = path.replace("<dir>", &self.dir.to_string_lossy());
        Ok((exit == Exit::Code(0)).then_some(path))
    }

    /// What `leanchecker` says of `module`; of slean's `.olean` files in `paths`, stock Lean's own as
    /// well. One at a time: stock Lean's crashes, now and then, when it is given two of which one
    /// imports the other (leanprover/lean4#17082).
    fn check<'a>(&'a self, n: usize, at: &'a Path, module: &str, paths: Option<&str>) -> Look<'a> {
        let (module, paths) = (module.to_string(), paths.map(String::from));
        Box::new(move || {
            let of = format!("of `import {module}`");
            let lake = self.bin.join("lake");
            let own = self.looking(at, lake, &["env", "leanchecker", &module]);
            let (exit, out) = self.run(&format!("{n}-leanchecker-{module}"), &own)?;
            let mut shown = vec![(
                format!("leanchecker {of}"),
                Some(exit),
                without_local_changes(&out),
            )];
            if let Some(paths) = &paths {
                let stock = self.with_stock()?;
                let spec = stock.looking(at, stock.bin.join("leanchecker"), &[&module]);
                let spec = spec.env("LEAN_PATH", paths);
                let log = format!("{n}-stock-leanchecker-{module}");
                // (It crashes on stock Lean's own files too, one run in three of some: only a crash
                // each time is an answer.)
                let died = |answer: &(Exit, String)| matches!(answer.0, Exit::Signal(_));
                let ask = || stock.run(&log, &spec);
                let (answer, _) = slean_test_env::again_after_a_crash(8, ask, died)?;
                shown.push((format!("{STOCKS_CHECKER} {of}"), Some(answer.0), answer.1));
            }
            Ok(shown)
        })
    }

    /// slean's `leanchecker` on all of `checked` that pass by themselves ([`Side::check`]): it is held to pass them
    /// together too, and stock Lean's isn't asked.
    fn check_together<'a>(
        &'a self,
        seen: &Seen,
        n: usize,
        at: &'a Path,
        checked: &[&str],
    ) -> Look<'a> {
        let passes = |m: &&&str| {
            let view = seen.views.get(&format!("leanchecker of `import {m}`"));
            view.is_some_and(|v| v.starts_with("exit code 0\n"))
        };
        let passed = checked.iter().filter(passes);
        let args: Vec<String> = ["env", "leanchecker"]
            .iter()
            .chain(passed)
            .map(|a| a.to_string())
            .collect();
        let asked = !checked.is_empty();
        Box::new(move || {
            if !asked {
                return Ok(vec![]);
            }
            let args: Vec<&str> = args.iter().map(String::as_str).collect();
            let (exit, out) = match self.slean && args.len() > 3 {
                true => self.run(
                    &format!("{n}-leanchecker"),
                    &self.looking(at, self.bin.join("lake"), &args),
                )?,
                false => (Exit::Code(0), String::new()),
            };
            Ok(vec![(
                "leanchecker of those together".into(),
                Some(exit),
                without_local_changes(&out),
            )])
        })
    }

    /// The first of `steps`' edits in the editor of the workspace `root`, before anything is built: each edited
    /// file that is open gets its new text, and what the editor then shows of it is kept.
    fn edit(
        &self,
        root: &str,
        steps: &[Step],
        editors: &mut BTreeMap<String, Editor>,
    ) -> Result<BTreeMap<String, String>, String> {
        let mut views = BTreeMap::new();
        let (Some(editor), Some((step, later))) = (editors.get_mut(root), steps.split_first())
        else {
            return Ok(views);
        };
        for path in &step.deletes {
            editor.forget(&self.dir.join(path))?;
        }
        for (path, text) in &step.writes {
            let file = self.dir.join(path);
            if editor.shows(&file) {
                let shown = editor.change(&file, text)?;
                let own = path.strip_prefix(&at_root(root, "")).unwrap_or(path);
                views.insert(format!("editor {own}"), self.without_paths(&shown));
                if !is_edited(later, path) {
                    editor.close(&file)?;
                }
            }
        }
        Ok(views)
    }
}

/// Makes `dir` a git repository of one commit, the same on both sides and in every run: its revision, which Lake prints. (The caller's
/// `GIT_AUTHOR_NAME` and the like go before any configuration. A run without them was compared with a kept result of one with them.)
fn commit(dir: &Path) -> Result<String, String> {
    let git = |args: &[&str]| -> Result<String, String> {
        let mut git = std::process::Command::new("git");
        for who in ["AUTHOR", "COMMITTER"] {
            git.env(format!("GIT_{who}_NAME"), "t")
                .env(format!("GIT_{who}_EMAIL"), "t@t")
                .env(format!("GIT_{who}_DATE"), "2026-01-01T00:00:00Z");
        }
        let o = git
            .args(["-c", "commit.gpgsign=false"])
            .args(args)
            .current_dir(dir)
            .env("GIT_CONFIG_GLOBAL", "/dev/null")
            .env("GIT_CONFIG_NOSYSTEM", "1")
            .output()
            .map_err(|e| format!("git: {e}"))?;
        match o.status.success() {
            true => Ok(String::from_utf8_lossy(&o.stdout).trim().to_string()),
            false => Err(format!(
                "git {args:?}: {}",
                String::from_utf8_lossy(&o.stderr)
            )),
        }
    };
    git(&["init", "-q", "."])?;
    git(&["add", "-A"])?;
    git(&["commit", "-q", "-m", "package"])?;
    git(&["rev-parse", "HEAD"])
}

/// Builds the packages (each a repository and its revision) with stock Lean, whose modules the real CDN
/// has (spec 035 FR22), packs them with `side`'s slean and publishes them to a mirror of its own under `top`,
/// as `cargo xtask cdn` does for the real one: the mirror's channel.
fn publish(side: &Side<'_>, top: &Path, packages: &[(String, String)]) -> Result<String, String> {
    let xtask = std::env::current_exe().map_err(|e| e.to_string())?;
    let toolchain = side.bin.parent().ok_or("a toolchain has a directory")?;
    let (toolchain, out) = (toolchain.to_string_lossy(), top.join("objects"));
    let mirror = top.join("mirror");
    let ran = |what: &str, side: &Side<'_>, spec: Spec| -> Result<(), String> {
        // Nothing of these builds is in the caches of the scenario's.
        let cache = top.join("cdn-cache");
        let spec = spec.env("LAKE_CACHE_DIR", cache.join("lake"));
        match side.run(what, &spec.env("XDG_CACHE_HOME", cache))? {
            (Exit::Code(0), _) => Ok(()),
            (exit, out) => Err(format!("{what}: {exit}: {out}")),
        }
    };
    let run = |what: &str, args: &[&str]| {
        let spec = side.spec(&side.dir, xtask.clone(), args);
        ran(what, side, spec)
    };
    let stock = side.with_stock()?;
    let mut args = vec!["cdn".to_string(), "publish".into(), "--mirror".into()];
    args.push(mirror.display().to_string());
    for (name, rev) in packages {
        let copy = top.join("sources").join(name);
        crate::fetch::copy_tree(&side.dir.join(name), &copy, &[])?;
        let build = stock.spec(&copy, stock.bin.join("lake"), &["build"]);
        ran(&format!("stock-build-{name}"), &stock, build)?;
        let project = format!("{name}@{rev}");
        let (ws, to) = (copy.to_string_lossy(), out.to_string_lossy());
        run(
            &format!("cdn-build-{name}"),
            &[
                "cdn",
                "build",
                "--workspace",
                &ws,
                "--toolchain",
                &toolchain,
                "--project",
                &project,
                "--out",
                &to,
            ],
        )?;
        let file = |suffix: &str| format!("{project}={to}/{project}{suffix}");
        args.extend(["--object".into(), file(".slean")]);
        args.extend(["--lake-files".into(), file(".lake.tar.zst")]);
    }
    run(
        "cdn-publish",
        &args.iter().map(String::as_str).collect::<Vec<_>>(),
    )?;
    let channel = std::fs::read_dir(&mirror)
        .map_err(|e| format!("{}: {e}", mirror.display()))?
        .flatten()
        .next()
        .ok_or("the mirror has no channel")?;
    Ok(format!("file://{}", channel.path().display()))
}

/// Writes the part files of `module` (`Adv/A`), as slean reads them from the file under `lib` that
/// holds them, to the files stock Lean gives them, under `to`; none for a module `lib` holds none of.
fn hold_out(lib: &Path, module: &str, to: &Path) -> Result<(), String> {
    let name = slean_base::modname::of_path(Path::new(module)).ok_or("no module")?;
    let base = to.join(module);
    if let Some(parent) = base.parent() {
        std::fs::create_dir_all(parent).map_err(|e| e.to_string())?;
    }
    let write = |part: Part, bytes: &[u8]| {
        let file = part.at(to.join(module));
        std::fs::write(&file, bytes).map_err(|e| format!("{}: {e}", file.display()))
    };
    if let Some(held) = slean_pack::held::find(lib, &name) {
        for (part, bytes) in slean_pack::held::module_files(&held)? {
            write(part, &bytes)?;
        }
    }
    if let Some(bytes) = slean_pack::ilean::get(&Part::Ilean.at(lib.join(module))) {
        write(Part::Ilean, &bytes)?;
    }
    Ok(())
}

/// A build's messages: Lake's output without the lines of its jobs (which modules a build runs,
/// and in which order, is slean's choice: DIFFERENCES.md, "`lake build` keeps an importer that read
/// nothing an edit changed") and the commands of those that failed (`trace: .> … lean …`: each
/// side's own files and variables), its lines sorted, as jobs end in any order, and before that the stacks of
/// panics left out (spec 040 FR102), which can't be told once their lines are sorted among the others.
fn build_messages(out: &str) -> String {
    let out = crate::normalize::without_backtraces(out);
    let mut lines: Vec<&str> = out
        .lines()
        .filter(|l| {
            !["✔ [", "⚠ [", "✖ [", "ℹ ["]
                .iter()
                .any(|g| l.starts_with(g))
        })
        .filter(|l| !l.starts_with("Build completed successfully") && !l.starts_with("trace: .> "))
        .collect();
    lines.sort_unstable();
    lines.join("\n")
}

/// A text of the editor's, of the build that readied a file's imports: without its jobs' numbers and
/// times (`✖ [4/8] Building Adv.B (1.2s)` as `✖ Building Adv.B`; each side runs, and so counts, its
/// own) and the commands of those that failed, as [`build_messages`] leaves them out. Jobs that end one behind the other come in the order of their
/// names, each with what it says, and so do those that the build lists at its end as failed: two that fail at once end in either order.
fn setup_messages(text: &str) -> String {
    let job = |l: &str| -> Option<String> {
        let (glyph, rest) = l.split_once(" [")?;
        let (number, rest) = rest.split_once("] ")?;
        let numbered = !number.is_empty()
            && number
                .bytes()
                .all(|b| b.is_ascii_digit() || matches!(b, b'/' | b'?'));
        if !["✔", "⚠", "✖", "ℹ"].contains(&glyph) || !numbered {
            return None;
        }
        let rest = match rest.rsplit_once(" (") {
            Some((job, time)) if time.ends_with("s)") => job,
            _ => rest,
        };
        Some(format!("{glyph} {rest}"))
    };
    let (mut out, mut jobs): (Vec<String>, Vec<Vec<String>>) = (vec![], vec![]);
    for l in text.split('\n').filter(|l| !l.starts_with("trace: .> ")) {
        match job(l) {
            Some(job) => jobs.push(vec![job]),
            None => match jobs.last_mut() {
                // (what a build says at its end is no job's)
                Some(of) if !ENDS_THE_JOBS.iter().any(|e| l.starts_with(e)) => {
                    of.push(l.to_string());
                }
                _ => {
                    jobs.sort();
                    out.extend(std::mem::take(&mut jobs).concat());
                    out.push(l.to_string());
                }
            },
        }
    }
    jobs.sort();
    out.extend(jobs.concat());
    if let Some(at) = out.iter().position(|l| l == ENDS_THE_JOBS[0]) {
        let failed = &mut out[at + 1..];
        let many = failed.iter().take_while(|l| l.starts_with("- ")).count();
        failed[..many].sort();
    }
    out.join("\n")
}

/// How the first line behind a build's last job begins.
const ENDS_THE_JOBS: [&str; 3] = [
    "Some required targets logged failures:",
    "Build completed successfully",
    "Failed to build module dependencies.",
];

/// The messages of `lean --json`, one `severity: text` each; lines that are no message as they are.
fn json_messages(out: &str) -> String {
    let mut s = String::new();
    for line in out.lines() {
        match serde_json::from_str::<serde_json::Value>(line) {
            Ok(m) if m.get("data").is_some() => {
                let field = |k: &str| m[k].as_str().unwrap_or_default().trim_end().to_string();
                s.push_str(&format!("{}: {}\n", field("severity"), field("data")));
            }
            _ => s.push_str(&format!("{line}\n")),
        }
    }
    s
}

/// The messages of a REPL's answer, as [`json_messages`] writes them, after what Lake said before it;
/// an answer without any (an error of the REPL's own) as it is.
fn repl_messages(out: &str) -> String {
    let answer = match out.starts_with('{') {
        true => 0,
        false => out.find("\n{").map_or(0, |i| i + 1),
    };
    let (before, answer) = out.split_at(answer);
    let answer = serde_json::from_str::<serde_json::Value>(answer.trim());
    let Some(messages) = answer
        .ok()
        .and_then(|a| a.get("messages").and_then(|m| m.as_array().cloned()))
    else {
        return out.to_string();
    };
    let mut s = before.to_string();
    for m in messages {
        let field = |k: &str| m[k].as_str().unwrap_or_default().trim_end().to_string();
        let severity = match field("severity").as_str() {
            "info" => "information".to_string(),
            other => other.to_string(),
        };
        s.push_str(&format!("{severity}: {}\n", field("data")));
    }
    s
}

/// A language server and what it published.
struct Editor {
    child: std::process::Child,
    to: std::process::ChildStdin,
    /// Each message, and why there are no more once there are none.
    from: std::sync::mpsc::Receiver<Result<serde_json::Value, String>>,
    /// The files open, by URI, with the version of each one's text.
    open: BTreeMap<String, i64>,
    /// Those that were open once, and aren't gone since.
    shown: BTreeSet<String>,
    next_id: i64,
}

impl Drop for Editor {
    fn drop(&mut self) {
        let _ = self.send(serde_json::json!({ "id": 0, "method": "shutdown", "params": null }));
        let _ = self.answer(0, Duration::from_secs(5));
        let _ = self.send(serde_json::json!({ "method": "exit" }));
        process::end_piped(&mut self.child, Duration::from_secs(5));
    }
}

impl Editor {
    fn start(spec: &Spec) -> Result<Editor, String> {
        let mut child = process::spawn_piped(spec)?;
        let to = child.stdin.take().ok_or("the server has no input")?;
        let out = child.stdout.take().ok_or("the server has no output")?;
        let (tx, from) = std::sync::mpsc::channel();
        slean_base::thread::spawn(move || {
            let mut out = std::io::BufReader::new(out);
            loop {
                let m = read_message(&mut out);
                let is_the_last = m.is_err();
                if tx.send(m).is_err() || is_the_last {
                    return;
                }
            }
        });
        let mut e = Editor {
            child,
            to,
            from,
            open: BTreeMap::new(),
            shown: BTreeSet::new(),
            next_id: 1,
        };
        e.request("initialize", serde_json::json!({ "capabilities": {} }))?;
        e.send(serde_json::json!({ "method": "initialized", "params": {} }))?;
        Ok(e)
    }

    fn send(&mut self, mut m: serde_json::Value) -> Result<(), String> {
        use std::io::Write;
        m["jsonrpc"] = "2.0".into();
        let text = m.to_string();
        write!(self.to, "Content-Length: {}\r\n\r\n{text}", text.len())
            .and_then(|()| self.to.flush())
            .map_err(|e| format!("the language server: {e}"))
    }

    /// Reads until the answer to request `id`; what the server published on the way, by method.
    fn answer(&mut self, id: i64, limit: Duration) -> Result<Vec<serde_json::Value>, String> {
        let until = std::time::Instant::now() + limit;
        let mut on_the_way = vec![];
        loop {
            let left = until.saturating_duration_since(std::time::Instant::now());
            let m = match self.from.recv_timeout(left) {
                Ok(Ok(m)) => m,
                Ok(Err(why)) => return Err(self.why(&why)),
                Err(e) => return Err(self.why(&e.to_string())),
            };
            if m.get("method").is_none() && m["id"] == id {
                on_the_way.push(m);
                return Ok(on_the_way);
            }
            // A request of the server's (a capability to register) is granted.
            if let (Some(_), Some(id)) = (m.get("method"), m.get("id")) {
                self.send(serde_json::json!({ "id": id, "result": null }))?;
            } else {
                on_the_way.push(m);
            }
        }
    }

    /// Why there's no answer, and what's known of the server by then: whether it still runs, how it ended, and the end of what it said on its standard error.
    fn why(&mut self, why: &str) -> String {
        let until = std::time::Instant::now() + Duration::from_secs(2);
        let ended = loop {
            match self.child.try_wait() {
                Ok(Some(status)) => break format!("it has ended ({status})"),
                Ok(None) if std::time::Instant::now() < until => {
                    std::thread::sleep(Duration::from_millis(20))
                }
                Ok(None) => break "it still runs".to_string(),
                Err(e) => break e.to_string(),
            }
        };
        let said = process::said_by(&self.child);
        format!("the language server did not answer: {why}; {ended}; on its standard error: {said}")
    }

    fn request(
        &mut self,
        method: &str,
        params: serde_json::Value,
    ) -> Result<Vec<serde_json::Value>, String> {
        let id = self.next_id;
        self.next_id += 1;
        self.send(serde_json::json!({ "id": id, "method": method, "params": params }))?;
        self.answer(id, STEP_TIMEOUT)
    }

    fn uri(file: &Path) -> String {
        crate::normalize::file_uri(file)
    }

    fn shows(&self, file: &Path) -> bool {
        self.open.contains_key(&Editor::uri(file))
    }

    fn has_shown(&self, file: &Path) -> bool {
        self.shown.contains(&Editor::uri(file))
    }

    /// `file` is gone: closed, and new to the editor should it come back.
    fn forget(&mut self, file: &Path) -> Result<(), String> {
        self.shown.remove(&Editor::uri(file));
        self.close(file)
    }

    fn close(&mut self, file: &Path) -> Result<(), String> {
        let uri = Editor::uri(file);
        if self.open.remove(&uri).is_some() {
            self.send(serde_json::json!({
                "method": "textDocument/didClose",
                "params": { "textDocument": { "uri": uri } },
            }))?;
        }
        Ok(())
    }

    /// Opens `file` (closing it first when it was open): the messages the server publishes for it.
    fn open(&mut self, file: &Path, text: &str) -> Result<String, String> {
        self.close(file)?;
        let uri = Editor::uri(file);
        self.open.insert(uri.clone(), 1);
        self.shown.insert(uri.clone());
        self.send(serde_json::json!({
            "method": "textDocument/didOpen",
            "params": {
                "textDocument": { "uri": uri, "languageId": "lean4", "version": 1, "text": text },
                "dependencyBuildMode": "once",
            },
        }))?;
        self.messages(&uri, 1)
    }

    /// Gives the open `file` a new text: the messages the server publishes for it.
    fn change(&mut self, file: &Path, text: &str) -> Result<String, String> {
        let uri = Editor::uri(file);
        let version = self.open.entry(uri.clone()).or_default();
        *version += 1;
        let version = *version;
        self.send(serde_json::json!({
            "method": "textDocument/didChange",
            "params": {
                "textDocument": { "uri": uri, "version": version },
                "contentChanges": [{ "text": text }],
            },
        }))?;
        self.messages(&uri, version)
    }

    /// The messages of version `version` of `uri`, once the server has published them all: each with
    /// its severity and place, in the order of their places.
    fn messages(&mut self, uri: &str, version: i64) -> Result<String, String> {
        let seen = self.request(
            "textDocument/waitForDiagnostics",
            serde_json::json!({ "uri": uri, "version": version }),
        )?;
        let last = seen.iter().rfind(|m| {
            m["method"] == "textDocument/publishDiagnostics"
                && m["params"]["uri"] == uri
                && m["params"]["version"] == version
        });
        let Some(last) = last else {
            return Ok(format!(
                "nothing published: {}",
                seen.last().cloned().unwrap_or_default()
            ));
        };
        let mut lines = vec![];
        for d in last["params"]["diagnostics"]
            .as_array()
            .into_iter()
            .flatten()
        {
            let severity = match d["severity"].as_i64() {
                Some(1) => "error",
                Some(2) => "warning",
                _ => "information",
            };
            let at = |end: &str, part: &str| d["range"][end][part].as_i64().unwrap_or_default();
            let place = (
                at("start", "line"),
                at("start", "character"),
                at("end", "line"),
                at("end", "character"),
            );
            let text = setup_messages(d["message"].as_str().unwrap_or_default().trim_end());
            lines.push((place, format!("{severity}: {text}\n")));
        }
        lines.sort();
        Ok(lines
            .iter()
            .map(|((l, c, m, d), text)| format!("{l}:{c}-{m}:{d} {text}"))
            .collect())
    }
}

/// One message of the language server protocol, or why there's none any more.
fn read_message(r: &mut impl std::io::BufRead) -> Result<serde_json::Value, String> {
    let mut len = 0usize;
    loop {
        let mut line = String::new();
        let read = r.read_line(&mut line);
        if read.map_err(|e| format!("its output can't be read: {e}"))? == 0 {
            return Err("its output has ended".to_string());
        }
        let line = line.trim_end();
        if line.is_empty() {
            break;
        }
        if let Some(n) = line.strip_prefix("Content-Length: ") {
            len = n.parse().map_err(|_| format!("no length: {line:?}"))?;
        }
    }
    let mut body = vec![0; len];
    let read = r.read_exact(&mut body);
    read.map_err(|e| format!("its output ends within a message: {e}"))?;
    serde_json::from_slice(&body).map_err(|e| {
        let start = String::from_utf8_lossy(&body[..body.len().min(200)]).into_owned();
        format!("no message: {e}: {start:?}")
    })
}

/// The key of the run of `scenario` by `side`, the toolchain `toolchain`, that `written` has gone over. (Which files it wrote is put down as for a
/// script, whose key this one begins as.)
fn kept_as(toolchain: H, scenario: H, side: &str, written: [&str; 2]) -> String {
    let mut k =
        crate::corpus::harness_key("rebuilds", crate::corpus::SCRIPT_KEY_VERSION, toolchain);
    k.hash(scenario).str(side);
    for text in written {
        k.str(text);
    }
    k.finish().hex()
}

/// Runs a scenario on one side.
fn run_side(
    ctx: &Ctx,
    t: &RebuildTask,
    scenario: &Scenario,
    slean: bool,
    fresh: bool,
) -> Result<RebuildRun, String> {
    let (bin, side_id) = crate::corpus::cmd_side(ctx, slean)?;
    // Stock Lean's run is the same for every form of slean's: made once, the others wait for it.
    static STOCK_RUNS: std::sync::Mutex<BTreeMap<PathBuf, std::sync::Arc<std::sync::Mutex<()>>>> =
        std::sync::Mutex::new(BTreeMap::new());
    let one = std::sync::Arc::clone(
        STOCK_RUNS
            .lock()
            .unwrap()
            .entry(t.file.clone())
            .or_default(),
    );
    let _one = (!slean).then(|| one.lock().unwrap());
    let side = if slean { t.form.name() } else { STOCK };
    let key = kept_as(side_id, ctx.file_hash(&t.file)?, side, WRITTEN_DOWN_BY);
    let ns = if slean {
        "slean-rebuilds"
    } else {
        "reference-rebuilds"
    };
    if !fresh && let Some(r) = ctx.cache.get::<RebuildRun>(ns, &key) {
        return Ok(r);
    }
    let (started, crashed) = (std::time::Instant::now(), process::crashed_runs());
    let safe: String = t
        .file
        .file_stem()
        .unwrap_or_default()
        .to_string_lossy()
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
        .collect();
    let top = ctx
        .work
        .join("runs")
        .join("rebuilds")
        .join(process_directory())
        .join(if slean { t.form.directory() } else { STOCK })
        .join(&safe);
    crate::fetch::remove_tree(&top)?;
    let dir = top.join("w");
    let logs = ctx
        .logs
        .join(ns)
        .join(if slean { t.form.directory() } else { STOCK })
        .join(&safe);
    for d in [&dir, &logs, &top.join("cache")] {
        std::fs::create_dir_all(d).map_err(|e| format!("{}: {e}", d.display()))?;
    }
    let dir = crate::normalize::real_path(&dir).map_err(|e| e.to_string())?;
    let mut side = Side {
        ctx,
        bin,
        slean,
        form: if slean { t.form } else { Form::Pack },
        dir: dir.clone(),
        cache: top.join("cache"),
        logs,
        cdn: None,
    };
    let write = |path: &str, text: &str, keep: bool| -> Result<(), String> {
        let p = dir.join(path);
        if let Some(parent) = p.parent() {
            std::fs::create_dir_all(parent).map_err(|e| e.to_string())?;
        }
        let before = std::fs::metadata(&p).and_then(|m| m.modified());
        // A lakefile names a package's repository by its place, in a string, where `\` would begin an escape: with `/` on Windows, too.
        let here = (path.ends_with("lakefile.toml") || path.ends_with("lakefile.lean"))
            .then(|| text.replace("<dir>", &crate::as_named(&dir)));
        std::fs::write(&p, here.as_deref().unwrap_or(text))
            .map_err(|e| format!("{}: {e}", p.display()))?;
        if keep && let Ok(t) = before {
            std::fs::File::options()
                .write(true)
                .open(&p)
                .and_then(|f| f.set_modified(t))
                .map_err(|e| format!("{}: {e}", p.display()))?;
        }
        Ok(())
    };
    // The lakefile of a workspace without one of its own, written when it changes.
    let sync = |files: &BTreeMap<String, String>, root: &str| -> Result<(), String> {
        if ["lakefile.toml", "lakefile.lean"]
            .iter()
            .any(|f| files.contains_key(&at_root(root, f)))
        {
            return Ok(());
        }
        let path = at_root(root, "lakefile.toml");
        let text = lakefile(files, root);
        if std::fs::read_to_string(dir.join(&path)).ok().as_deref() != Some(text.as_str()) {
            write(&path, &text, false)?;
        }
        Ok(())
    };
    let mut files = scenario.files.clone();
    for (path, text) in &files {
        write(path, text, false)?;
    }
    if !scenario.packages.is_empty() {
        let mut packages = vec![];
        for name in &scenario.packages {
            packages.push((name.clone(), commit(&dir.join(name))?));
        }
        if slean {
            side.cdn = Some(publish(&side, &top, &packages)?);
        }
    }
    let side = side;
    if slean && t.form == Form::Many {
        for root in scenario.roots() {
            for i in 0..MORE_MODULES {
                let path = at_root(root, &format!("{MORE}/M{i:02}.lean"));
                write(
                    &path,
                    &format!("def Adv.More.m{i:02} : Nat := {i}\n"),
                    false,
                )?;
            }
        }
    }
    let mut root = scenario.root.clone();
    let mut editors = BTreeMap::new();
    sync(&files, &root)?;
    // A scenario whose toolchains take turns looks at the modules with the toolchain at hand, and at
    // no editor.
    let turns = scenario.first != Turn::Slean || scenario.steps.iter().any(|s| s.turn.is_some());
    let stock = side.with_stock()?;
    let other = side.with(
        side.bin.clone(),
        slean,
        match side.form {
            Form::Olean => Form::Pack,
            _ => Form::Olean,
        },
    );
    let whose = |turn: Turn| match turn {
        Turn::Slean => &side,
        Turn::Stock => &stock,
        Turn::Other => &other,
    };
    let mut now = whose(scenario.first);
    let roots = scenario.roots();
    let mut modules = modules_of(&files, &root, &roots);
    let look = |by: &Side<'_>, n, files: &_, modules: &_, root: &str, editors: &mut _| {
        let editors = (!turns).then_some(editors);
        let mut seen = by.look(n, files, modules, root, scenario, editors)?;
        if turns {
            // Each toolchain leaves its own files beside the other's.
            seen.files.clear();
        }
        Ok::<_, String>(seen)
    };
    let mut steps = vec![look(now, 0, &files, &modules, &root, &mut editors)?];
    for (i, step) in scenario.steps.iter().enumerate() {
        for path in &step.deletes {
            files.remove(path);
            let p = dir.join(place_of(&scenario.packages, &root, path));
            std::fs::remove_file(&p).map_err(|e| format!("{}: {e}", p.display()))?;
        }
        let edited = side.edit(&root, &scenario.steps[i..], &mut editors)?;
        for (path, text) in &step.writes {
            files.insert(path.clone(), text.clone());
            let path = place_of(&scenario.packages, &root, path);
            write(&path, text, step.keep_times)?;
        }
        if let Some(r) = &step.root {
            root = r.clone();
        }
        if step.clean {
            crate::fetch::remove_tree(&side.dir.join(at_root(&root, ".lake")))?;
        }
        sync(&files, &root)?;
        std::thread::sleep(Duration::from_secs(step.wait));
        if let Some(turn) = step.turn {
            now = whose(turn);
        }
        modules.extend(modules_of(&files, &root, &roots));
        let mut seen = look(now, i + 1, &files, &modules, &root, &mut editors)?;
        seen.views.extend(edited);
        steps.push(seen);
    }
    drop(editors);
    drop((stock, other));
    drop(side);
    let _ = crate::fetch::remove_tree(&top);
    let run = RebuildRun {
        steps,
        usage: Usage::wall(started.elapsed()),
    };
    if !run.steps.iter().any(|s| s.limited) && process::crashed_runs() == crashed {
        ctx.cache.put(ns, &key, &run)?;
    }
    Ok(run)
}

/// `answer` without what Lake says, before anything it runs, of each package a step has edited: a line
/// (`warning: dep: repository has local changes:`) and the package's directory, or, up to Lean 4.34.1, one line that has it
/// (`warning: dep: repository '<dir>/dep' has local changes`).
fn without_local_changes(answer: &str) -> String {
    let mut lines = answer.split_inclusive('\n');
    let mut s = String::new();
    while let Some(l) = lines.next() {
        let line = l.trim_end();
        let in_one = line.contains(": repository '") && line.ends_with("' has local changes");
        if line.ends_with(" repository has local changes:") {
            lines.next();
        } else if !in_one {
            s.push_str(l);
        }
    }
    s
}

/// The directory `own` of a side whose form has the directory `form`, as official Lean's side in a run of nobody's has it: as long, and the same whoever ran.
fn as_of_one_place(own: &str, form: &str) -> String {
    let sep = std::path::MAIN_SEPARATOR;
    own.replace(
        &format!("{sep}{}{sep}", process_directory()),
        &format!("{sep}{:010}{sep}", 0),
    )
    .replace(&format!("{sep}{form}{sep}"), &format!("{sep}{STOCK}{sep}"))
}

/// A file of the workspace as the scenario names it, from what a run says of it: below the workspace's `<dir>`, with `/` on Windows too.
fn in_scenario(file: &str) -> String {
    let file = file.strip_prefix("<dir>").unwrap_or(file);
    let file = crate::as_named(Path::new(file));
    file.trim_start_matches('/').to_string()
}

/// Whether an answer of `lean`'s (its exit code, then its messages) is the error of an import that
/// is not there.
fn import_refused(answer: &str) -> bool {
    let answer = without_local_changes(answer);
    let first = answer.split_once('\n').map_or("", |(_, messages)| messages);
    ["error: object file ", "error: unknown module prefix "]
        .iter()
        .any(|e| first.starts_with(e))
}

/// The messages of the build that `answer`, slean's editor's of a file, says went wrong before it.
fn failed_before(answer: &str) -> Option<impl Iterator<Item = &str>> {
    let (first, rest) = answer.split_once('\n')?;
    let lake = first.strip_prefix("0:0-1:0 error: `<toolchain>")?;
    let own = ["/bin/lake", r"\bin\lake.exe"]
        .iter()
        .find_map(|l| lake.strip_prefix(l))?
        .strip_prefix(" setup-file ")?
        .strip_suffix(" -` failed:")?;
    let said = rest.trim_end().strip_prefix("\nstderr:\n")?;
    let said = said.strip_suffix("\nFailed to build module dependencies.")?;
    // (a job's line has no number here, `setup_messages`; what's left of the file's own is that its import failed)
    let job = |l: &str| ["✔ ", "⚠ ", "✖ ", "ℹ "].iter().any(|g| l.starts_with(g));
    Some(said.lines().filter(move |l| !job(l) && !l.contains(own)))
}

/// spec 031 FR138: of a file that imports the root of a `lean_exe`, slean's editor builds the root first, as both sides do with a library's
/// module. So after a build that failed it says what went wrong in that `build`, where stock Lean's editor, which builds nothing for such an
/// import, says that a module's file isn't there, or reads the root's old one though its own build lists the root as failed (`theirs`).
/// Whether `answer` is that, and has no line that stock Lean's build hasn't got, but for what it says of a circle of imports: that begins where
/// a build came upon it, and the import that's called bad there is another one of the circle's.
fn says_what_the_build_said(answer: &str, theirs: &str, build: &str) -> bool {
    let refused = ["object file ", "unknown module prefix "]
        .iter()
        .any(|e| theirs.starts_with(&format!("0:0-0:0 error: {e}")));
    let of_build: BTreeSet<&str> = build.lines().collect();
    let circle = of_build.contains("error: build cycle detected:");
    let failed = |module: &str| of_build.contains(format!("- {module}").as_str());
    let around = |l: &str| {
        let bad = l
            .strip_prefix("error: ")
            .and_then(|l| l.split_once(".lean: bad import '"));
        circle
            && match bad {
                Some((file, module)) => {
                    failed(&file.replace(['/', '\\'], ".")) && failed(module.trim_end_matches('\''))
                }
                None => l.starts_with("  ") && l.contains("/+"),
            }
    };
    let Some(said) = failed_before(answer) else {
        return false;
    };
    let said: Vec<&str> = said.collect();
    (refused || failed(ROOT))
        && said.iter().any(|l| l.starts_with("error: "))
        && said.iter().all(|l| of_build.contains(l) || around(l))
}

/// spec 031 FR138: whether `answer`, slean's editor's, refuses an import of `module` since no library has it.
fn refuses_what_no_library_has(answer: &str, module: &str) -> bool {
    let line =
        format!(": imports `{module}`, which no library or executable of the workspace has.");
    let own = answer.lines().filter(|l| l.contains(&line)).count();
    own == 1 && failed_before(answer).is_some_and(|mut others| others.all(|l| l.ends_with(':')))
}

/// Whether what a view shows is a crash: its command's own, or that of what `lake env` ran.
fn crashed(view: &str) -> bool {
    view.starts_with("killed by signal ") || view.starts_with("exit code 139\n")
}

/// Where slean's `run` shows something else than stock Lean's `reference`, step by step; `store`
/// keeps the module files whose bytes differ, to compare what they hold.
fn differences(
    scenario: &Scenario,
    reference: &RebuildRun,
    run: &RebuildRun,
    store: &Path,
) -> Vec<String> {
    let mut out = vec![];
    for (n, (r, s)) in reference.steps.iter().zip(&run.steps).enumerate() {
        let title = match n {
            0 => "the first build".to_string(),
            _ => format!("step {n} ({})", scenario.steps[n - 1].title),
        };
        let step = n.checked_sub(1).map(|i| &scenario.steps[i]);
        let fails = step.map_or(scenario.fails, |s| s.fails);
        let mut no_library: BTreeSet<&String> = step.iter().flat_map(|s| &s.no_library).collect();
        for (view, text) in &s.views {
            // slean's second `lean` run and its REPL are held to stock Lean's one run, and stock
            // Lean's checker on slean's files to its run on its own.
            let of = [
                ("lean again", "lean"),
                ("repl", "lean"),
                (STOCKS_CHECKER, "leanchecker"),
            ]
            .iter()
            .find_map(|(own, of)| Some(format!("{of}{}", view.strip_prefix(own)?)));
            let theirs = r.views.get(of.as_deref().unwrap_or(view));
            let theirs = theirs.cloned().unwrap_or_default();
            // A REPL's answer has no exit code, and says nothing of an import that is refused (Lean's
            // `IO.processCommands` keeps the messages of the commands, not the header's): what
            // follows then runs on an empty environment, where it finds nothing.
            let theirs = match view.starts_with("repl") {
                true if import_refused(&theirs) && !text.contains("information: ") => continue,
                // (Its exit code is kept when it is not 0: `lake env` itself failed.)
                true if text.starts_with("exit code ") => theirs,
                true => theirs.split_once('\n').map_or("", |(_, t)| t).to_string(),
                false => theirs,
            };
            // Asked for `Dep`, `leanchecker` checks `Dep.Basic` too, and stock Lean's crashes, now and
            // then, on modules of which one imports the other (leanprover/lean4#17082): no answer
            // to hold slean's to, but that it has one.
            if view.contains("leanchecker") && crashed(&theirs) && !crashed(text) {
                continue;
            }
            if !crate::normalize::same_output(text, &theirs) {
                let build = r.views.get("build").map_or("", String::as_str);
                let root = fails && *view == format!("editor of `import {ROOT}`");
                if root && says_what_the_build_said(text, &theirs, build) {
                    continue;
                }
                let refused = |m: &&&String| refuses_what_no_library_has(text, m);
                if view.starts_with("editor")
                    && let Some(m) = no_library.iter().find(refused).copied()
                {
                    no_library.remove(m);
                    continue;
                }
                out.push(format!(
                    "{title}: {view}{} (- reference, + slean):\n{}",
                    of.map_or(String::new(), |of| format!(" against stock Lean's {of}")),
                    crate::normalize::line_diff(&theirs, text, 12)
                ));
            }
        }
        out.extend(no_library.iter().map(|m| {
            format!("{title}: slean's editor doesn't refuse an import of `{m}`, against its `--! no-library`")
        }));
        for view in r.views.keys().filter(|v| !s.views.contains_key(*v)) {
            out.push(format!("{title}: slean has no {view}"));
        }
        for d in crate::corpus::artifact_differences_in(&r.files, &s.files, store).differ {
            out.push(format!("{title}: {d}"));
        }
        for (file, why) in s.alone.iter().filter(|(f, _)| !scenario.alone.contains(*f)) {
            out.push(format!(
                "{title}: {file} had a process of its own ({why}), so nothing that another module's run left could \
                 show there. What needs one belongs into a module by itself, which `--! alone` names"
            ));
        }
    }
    let never = |f: &&String| !run.steps.iter().any(|s| s.alone.contains_key(*f));
    let never = scenario.alone.iter().filter(never);
    out.extend(
        never.map(|f| format!("{f} never had a process of its own, against its `--! alone`")),
    );
    out
}

pub fn check(ctx: &Ctx, item: &Item, t: &RebuildTask) -> Result<ItemResult, String> {
    let text =
        std::fs::read_to_string(&t.file).map_err(|e| format!("{}: {e}", t.file.display()))?;
    let scenario = parse(&text).map_err(|e| format!("{}: {e}", t.file.display()))?;
    let mut reference = run_side(ctx, t, &scenario, false, false)?;
    // The scenario itself: stock Lean's builds fail where it says so, and only there.
    let says = std::iter::once(scenario.fails).chain(scenario.steps.iter().map(|s| s.fails));
    for (n, (seen, fails)) in reference.steps.iter().zip(says).enumerate() {
        let build = seen.views.get("build").cloned().unwrap_or_default();
        if build.starts_with("exit code 0\n") == fails {
            return Err(format!(
                "the scenario is wrong: build {n} of stock Lean's {}: {build}",
                if fails {
                    "succeeds, against its `--! fails`"
                } else {
                    "fails"
                }
            ));
        }
        // The probe prints every module it reads: a scenario whose probe does not compares nothing.
        let lean = seen.views.get("lean").cloned().unwrap_or_default();
        if !fails && !lean.contains("\ninformation: module ") {
            return Err(format!(
                "the probe prints no module after build {n}: {lean}"
            ));
        }
    }
    let mut res = ItemResult {
        reference_ok: Some(true),
        reference_usage: Some(reference.usage),
        ..ItemResult::new(&item.id, Mode::Elab)
    };
    if ctx.slean.is_none() {
        return Ok(res);
    }
    let mut run = run_side(ctx, t, &scenario, true, false)?;
    let store = ctx.work.join("olean-store");
    let mut diffs = differences(&scenario, &reference, &run, &store);
    // spec 040 FR58: a side ran before its files were kept: both run again, once.
    if diffs
        .iter()
        .any(|d| d.ends_with(crate::corpus::NOT_COMPARED))
    {
        reference = run_side(ctx, t, &scenario, false, true)?;
        run = run_side(ctx, t, &scenario, true, true)?;
        diffs = differences(&scenario, &reference, &run, &store);
    }
    res.slean_usage = Some(run.usage);
    res.status = if diffs.is_empty() {
        Status::Pass
    } else {
        res.detail = format!(
            "{} difference(s) in {} builds:\n{}",
            diffs.len(),
            run.steps.len(),
            diffs
                .iter()
                .take(20)
                .cloned()
                .collect::<Vec<_>>()
                .join("\n")
        );
        Status::Fail
    };
    Ok(res)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 040 FR93: where a language server gives no answer, the oracle says why it reads no more of it.
    #[test]
    fn a_server_without_an_answer_says_why() {
        let read = |text: &[u8]| read_message(&mut &*text).unwrap_err();
        assert_eq!(read(b""), "its output has ended");
        let said = read(b"Content-Length: 9\r\n\r\n{\"id\"");
        assert!(
            said.starts_with("its output ends within a message"),
            "{said}"
        );
        let said = read(b"Content-Length: x\r\n\r\n");
        assert_eq!(said, "no length: \"Content-Length: x\"");
        let said = read(b"Content-Length: 5\r\n\r\nPANIC");
        assert!(
            said.starts_with("no message") && said.ends_with("\"PANIC\""),
            "{said}"
        );
        let whole = read_message(&mut &b"Content-Length: 8\r\n\r\n{\"id\":1}"[..]);
        assert_eq!(whole.unwrap()["id"], 1);
    }

    /// spec 040 FR93: and what became of the server by then: that it has ended and how, or that it still runs, and what it said on its standard error.
    #[test]
    #[cfg(unix)]
    fn a_server_that_answers_nothing_is_described() {
        let dir = std::env::temp_dir();
        let of = |script: &str| {
            let spec = Spec::new("sh", &dir).args(["-c", script]);
            let Err(said) = Editor::start(&spec) else {
                panic!("it answers");
            };
            said
        };
        let said = of("read a; echo 'no room' >&2; exit 7");
        let says = [
            "its output has ended",
            "it has ended (exit status: 7)",
            "\"no room\\n\"",
        ];
        assert!(says.iter().all(|what| said.contains(what)), "{said}");
        let said = of("read a; exec 1>&-; echo 'still here' >&2; sleep 30");
        let says = ["its output has ended", "it still runs", "\"still here\\n\""];
        assert!(says.iter().all(|what| said.contains(what)), "{said}");
    }

    const TEXT: &str = "What it is about.\n\n--! file Adv/A.lean\ndef a := 10\n\n--! file Main.lean\nimport Adv.A\n--! probe\n#eval a\n\
        --! step a := 20\n--! edit Adv/A.lean: := 10 ==> := 20\\ndef b := 1\n--! step again\n--! step gone\n--! fails\n--! keep-times\n--! wait 3\n--! toolchain other\n\
        --! delete Main.lean\n--! file Adv/B.lean\nimport Adv.A\n--! root two\n--! clean\n";

    /// spec 040 FR93: a directory given through a link is the same in what the two sides print: stock
    /// Lean's `lake` names itself by its real path, slean's by the one it was called with.
    #[cfg(unix)]
    #[test]
    fn a_directory_behind_a_link_is_named_as_one_word() {
        let dir = std::env::temp_dir().join(format!("slean-rebuilds-{}", std::process::id()));
        let (real, link) = (dir.join("real"), dir.join("link"));
        std::fs::create_dir_all(&real).unwrap();
        std::os::unix::fs::symlink(&real, &link).unwrap();
        let of = |bin: &Path| format!("`{}/bin/lake setup-file` failed", bin.display());
        let paths = [(link.as_path(), "<toolchain>")];
        let words = [&link, &real].map(|p| without_paths(&of(p), &paths));
        let _ = std::fs::remove_dir_all(&dir);
        assert_eq!(words, ["`<toolchain>/bin/lake setup-file` failed"; 2]);
    }

    /// spec 040 FR93: a package's revision is the same whoever runs the oracle: what `git` itself gives a commit of this one file by `t`, on
    /// the first of January 2026.
    #[test]
    fn a_package_s_revision_doesn_t_say_who_ran_it() {
        const DIR: &str = "SLEAN_TEST_COMMITS";
        if let Some(dir) = std::env::var_os(DIR) {
            println!("revision {}", commit(Path::new(&dir)).unwrap());
            return;
        }
        let top = std::env::temp_dir().join(format!("slean-revision-{}", std::process::id()));
        for who in [None, Some("somebody")] {
            let dir = top.join(who.unwrap_or("nobody"));
            std::fs::create_dir_all(&dir).unwrap();
            std::fs::write(dir.join("A.lean"), "def a := 1\n").unwrap();
            let mut run = std::process::Command::new(std::env::current_exe().unwrap());
            run.args(["--exact", "--nocapture"])
                .arg("rebuilds::tests::a_package_s_revision_doesn_t_say_who_ran_it")
                .env(DIR, &dir);
            for name in [
                "GIT_AUTHOR_NAME",
                "GIT_AUTHOR_EMAIL",
                "GIT_COMMITTER_NAME",
                "GIT_COMMITTER_EMAIL",
            ] {
                match who {
                    Some(who) => run.env(name, who),
                    None => run.env_remove(name),
                };
            }
            let out = String::from_utf8(run.output().unwrap().stdout).unwrap();
            let is = "revision 07a958442f97e5ccd160772b52c274dc03cf63c7";
            assert!(out.contains(is), "{who:?}: {out}");
        }
        let _ = std::fs::remove_dir_all(&top);
    }

    /// spec 040 FR93: a scenario's files, edits (the old text exactly once), deletions and steps.
    #[test]
    fn a_scenario_is_its_files_and_the_texts_its_steps_leave() {
        let s = parse(TEXT).unwrap();
        assert_eq!(s.files["Adv/A.lean"], "def a := 10\n\n");
        assert_eq!(s.probe, "#eval a\n");
        let more = TEXT.replace("#eval a\n", "import B\n#eval a\n--! refused\n#eval b\n");
        let text = probe(["Adv.A"].into_iter(), &parse(&more).unwrap());
        assert!(text.starts_with("import Lean\nimport Adv.A\nimport B\n"));
        assert!(text.ends_with(&format!(
            "#eval a\nrun_cmd Lean.logInfo \"{REFUSED}\"\n#eval b\n"
        )));
        assert_eq!(s.steps.len(), 3);
        assert_eq!(
            s.steps[0].writes["Adv/A.lean"],
            "def a := 20\ndef b := 1\n\n"
        );
        assert_eq!(
            s.steps[1],
            Step {
                title: "again".into(),
                ..Step::default()
            }
        );
        assert!(s.steps[2].keep_times && s.steps[2].fails && s.steps[2].clean && !s.fails);
        assert_eq!(
            (s.root.as_str(), s.steps[2].root.as_deref()),
            ("", Some("two"))
        );
        assert_eq!(s.steps[2].deletes, ["Main.lean"]);
        assert_eq!((s.steps[1].wait, s.steps[2].wait), (0, 3));
        assert_eq!((s.first, s.steps[2].turn), (Turn::Slean, Some(Turn::Other)));
        assert_eq!(s.steps[2].writes["Adv/B.lean"], "import Adv.A\n");
        // (which of its files the editor keeps: those that a step still edits)
        let edited = |from: usize, path| is_edited(&s.steps[from..], path);
        assert!(edited(0, "Adv/A.lean") && !edited(1, "Adv/A.lean"));
        assert!(edited(0, "Adv/B.lean") && !edited(0, "Main.lean") && !edited(3, "Adv/B.lean"));
        let again = "About.\n--! file A.lean\n1\n--! step\n--! delete A.lean\n--! step\n--! file A.lean\n2\n";
        let again = parse(again).unwrap();
        assert!(!is_edited(&again.steps, "A.lean") && is_edited(&again.steps[1..], "A.lean"));
        let many = parse(
            "About.\n--! files 12 Adv/M#.lean\ndef m# := #\n--! step\n--! edit Adv/M11.lean: 11 := 11 ==> 11 := 0\n",
        )
        .unwrap();
        assert_eq!(many.files.len(), 12);
        assert_eq!(many.files["Adv/M03.lean"], "def m03 := 03\n");
        assert_eq!(many.steps[0].writes["Adv/M11.lean"], "def m11 := 0\n");
        for bad in [
            TEXT.replace(":= 10 ==>", ":= 11 ==>"),
            TEXT.replace("--! delete Main.lean", "--! delete Nain.lean"),
            TEXT.replace("What it is about.", ""),
            TEXT.replace("--! step again", "--! stop"),
            "About.\n--! file A.lean\n".into(),
        ] {
            assert!(parse(&bad).is_err(), "{bad}");
        }
    }

    /// spec 040 FR7: a kept run is of the same scenario, side and toolchain, and written down in the same way. That's asked of the files that do it, so that
    /// no change to them has to say so by hand.
    #[test]
    fn a_kept_run_goes_by_what_wrote_it_down() {
        let [here, normalize] = WRITTEN_DOWN_BY;
        assert!(
            here.contains("\nfn setup_messages(") && normalize.contains("\npub fn same_output(")
        );
        let [another_here, another_normalize] = [here, normalize].map(|text| format!("{text} "));
        let (toolchain, scenario) = (crate::hash::bytes(b"t"), crate::hash::bytes(b"s"));
        let of = |written| kept_as(toolchain, scenario, STOCK, written);
        let keys = [
            of([here, normalize]),
            of([&another_here, normalize]),
            of([here, &another_normalize]),
            kept_as(scenario, toolchain, STOCK, WRITTEN_DOWN_BY),
            kept_as(toolchain, scenario, ".slean", WRITTEN_DOWN_BY),
        ];
        assert_eq!(keys[0], of(WRITTEN_DOWN_BY));
        assert_eq!(keys.iter().collect::<BTreeSet<_>>().len(), 5);
    }

    /// spec 040 FR93: the messages compared are the build's own, whatever ran and in which order.
    #[test]
    fn a_builds_messages_leave_its_jobs_out() {
        let stock = "ℹ [1/3] Built Adv.A (1.2s)\n⚠ [2/3] Replayed Adv.B\nwarning: Adv/B.lean:1:0: x\nBuild completed successfully (3 jobs).\n";
        assert_eq!(build_messages(stock), "warning: Adv/B.lean:1:0: x");
        assert_eq!(
            build_messages(
                "⚠ [1/2] Replayed Adv.B\ntrace: .> LEAN_PATH=x lean B.lean -o B.slean\nwarning: Adv/B.lean:1:0: x\n"
            ),
            build_messages(stock)
        );
    }

    /// spec 040 FR102: nor the stacks of what panics while it runs, whose lines would be sorted among the others.
    #[test]
    fn a_builds_messages_have_no_panics_stacks() {
        let of = |library: &str, at: &str| {
            let stack =
                format!("backtrace:\n{library}(f+0x6e) [{at}]\n/lib/libc.so.6(+0x9a) [{at}]\n");
            let panic = "PANIC at f M:1:2: no\n";
            format!(
                "ℹ [1/2] Built Adv.A (1.2s)\n{panic}{stack}{panic}{stack}info: Adv/A.lean:1:0: x\n"
            )
        };
        let stock = build_messages(&of("/lib/libleanshared.so", "0x7f3e"));
        assert_eq!(stock, build_messages(&of("/bin/lean", "0x56")));
        let panics = "PANIC at f M:1:2: no\nPANIC at f M:1:2: no\n";
        assert_eq!(stock, format!("{panics}info: Adv/A.lean:1:0: x"));
    }

    /// spec 040 FR93: an editor's messages do not depend on which jobs a build had, nor on their times.
    #[test]
    fn an_editors_messages_leave_job_numbers_out() {
        assert_eq!(
            setup_messages(
                "`lake setup-file` failed:\n✖ [4/8] Building Adv.B (418ms)\ntrace: .> LEAN_PATH=x lean B.lean\nerror: [1/2] x (2s)"
            ),
            "`lake setup-file` failed:\n✖ Building Adv.B\nerror: [1/2] x (2s)"
        );
    }

    /// spec 040 FR93: nor on which of two jobs that fail at once ends first (`versions_switched`, Dec 27, 2026: the module that isn't there any
    /// more, and the file that imports it). What a job says stays behind it, and what the build says at its end stays there.
    #[test]
    fn an_editors_messages_don_t_say_which_job_was_first() {
        let own = "✖ [2/3] Running setup-file <dir>/Probe_Adv_Extra.lean (3ms)\nerror: <dir>/Probe_Adv_Extra.lean: bad import 'Adv.Extra'\n";
        let module = "✖ [3/3] Running Adv.Extra (4ms)\nerror: no such file or directory\n  file: <dir>/Adv/Extra.lean\n";
        // (Lake lists what failed as it ended, too)
        let says = |jobs: [&str; 2]| {
            let failed = jobs.iter().filter_map(|j| {
                let caption = j.split_once("Running ")?.1.split_once(" (")?.0;
                Some(format!("- {caption}\n"))
            });
            let (failed, jobs) = (failed.collect::<String>(), jobs.concat());
            format!(
                "`lake setup-file` failed:\n\nstderr:\n{jobs}Some required targets logged failures:\n{failed}Failed to build module dependencies.\n"
            )
        };
        let one = setup_messages(&says([module, own]));
        assert_eq!(one, setup_messages(&says([own, module])));
        let lines: Vec<&str> = one.lines().collect();
        assert_eq!(lines[3], "✖ Running Adv.Extra");
        assert_eq!(lines[5], "  file: <dir>/Adv/Extra.lean");
        assert_eq!(lines[6], "✖ Running setup-file <dir>/Probe_Adv_Extra.lean");
        assert_eq!(
            lines[8..],
            [
                "Some required targets logged failures:",
                "- Adv.Extra",
                "- setup-file <dir>/Probe_Adv_Extra.lean",
                "Failed to build module dependencies."
            ]
        );
        // another message, or a job more, is still another text
        let other = module.replace("no such file", "no file");
        assert_ne!(one, setup_messages(&says([&other, own])));
        assert_ne!(one, setup_messages(&says([module, ""])));
    }

    /// spec 040 FR93: a module is named from its package's directory, whichever it lies in.
    #[test]
    fn a_module_is_named_from_its_packages_directory() {
        let files = [
            "app/lakefile.toml",
            "app/Adv/A.lean",
            "app/Main.lean",
            "dep/lakefile.lean",
            "dep/Dep/In/B.lean",
            "Adv/C.lean",
            "one/Adv/D.lean",
            "two/Adv/E.lean",
        ];
        let files = files.iter().map(|f| (f.to_string(), String::new()));
        let files: BTreeMap<String, String> = files.collect();
        let of = |root: &'static str, roots: &[&'static str]| -> Vec<String> {
            let modules = modules_of(&files, root, &roots.iter().copied().collect());
            modules.into_iter().collect()
        };
        assert_eq!(
            of("app", &["app"]),
            [
                "Adv.A",
                "Adv.C",
                "Dep.In.B",
                "Main",
                "one.Adv.D",
                "two.Adv.E"
            ]
        );
        // Two checkouts, without lakefiles of their own: each sees its own modules.
        assert_eq!(
            of("one", &["one", "two"]),
            ["Adv.A", "Adv.C", "Adv.D", "Dep.In.B", "Main"]
        );
        assert_eq!(
            of("two", &["one", "two"]),
            ["Adv.A", "Adv.C", "Adv.E", "Dep.In.B", "Main"]
        );
        let packages = ["dep".to_string()];
        let at = |path| place_of(&packages, "app", path);
        assert_eq!(
            at("dep/Dep/In/B.lean"),
            "app/.lake/packages/dep/Dep/In/B.lean"
        );
        assert_eq!(at("depot/C.lean"), "depot/C.lean");
    }

    /// spec 040 FR93: `lean --json`'s messages and the REPL's read the same.
    #[test]
    fn a_repls_messages_read_as_leans() {
        let lean =
            "{\"severity\":\"information\",\"data\":\"5\\n\",\"pos\":{\"line\":1,\"column\":0}}\n";
        let repl =
            "{\"messages\":\n [{\"severity\": \"info\", \"data\": \"5\"}],\n \"env\": 0}\n\n";
        assert_eq!(json_messages(lean), "information: 5\n");
        assert_eq!(repl_messages(repl), json_messages(lean));
        let said = "warning: dep has local changes\n";
        let (repl, lean) = (format!("{said}{repl}"), format!("{said}{lean}"));
        assert_eq!(repl_messages(&repl), json_messages(&lean));
    }

    /// spec 040 FR93: an import that is refused is seen behind what Lake says of an edited package.
    #[test]
    fn a_refused_import_is_seen_behind_what_lake_says() {
        let said = "warning: dep: repository has local changes:\n  <dir>/dep\n";
        let refused = "error: object file 'B.olean' of module B does not exist\n";
        assert!(import_refused(&format!("exit code 1\n{refused}")));
        assert!(import_refused(&format!("exit code 1\n{said}{refused}")));
        let until_4_34 = "warning: dep: repository '<dir>/dep' has local changes\n";
        assert!(import_refused(&format!(
            "exit code 1\n{until_4_34}{refused}"
        )));
        assert!(!import_refused(&format!(
            "exit code 1\n{said}error: x\n{refused}"
        )));
        assert!(!import_refused("exit code 0\n"));
    }

    /// spec 031 FR138, spec 040 FR93: of a file that imports a program's root, slean's editor may say what went wrong in the step's build, and
    /// nothing else, where stock Lean's says that a file isn't there. That a module has no library is said where the scenario says so.
    #[test]
    fn an_editor_says_of_a_programs_root_what_the_build_said() {
        let theirs = "0:0-0:0 error: object file '<dir>/A.olean' of module Adv.A does not exist\n";
        let build = "exit code 1\n- Adv.A\n  hint\nSome required targets logged failures:\nerror: Adv/A.lean:1:0: x\nerror: build failed";
        let says = |lines: &str| {
            format!(
                "0:0-1:0 error: `<toolchain>/bin/lake setup-file <dir>/Probe_Main.lean -` failed:\n\nstderr:\n{lines}\nFailed to build module dependencies.\n"
            )
        };
        let good = says(
            "✖ Building Adv.A\nerror: Adv/A.lean:1:0: x\n  hint\nSome required targets logged failures:\n- Adv.A",
        );
        assert!(says_what_the_build_said(&good, theirs, build));
        for (answer, theirs) in [
            // (a message that the build hasn't got; none at all; an answer of another kind; and stock Lean's that is no refusal)
            (good.replace("1:0: x", "1:0: y"), theirs),
            (says("✖ Building Adv.A"), theirs),
            ("5:0-5:7 information: 10\n".to_string(), theirs),
            (good.clone(), "5:0-5:7 information: 10\n"),
        ] {
            assert!(
                !says_what_the_build_said(&answer, theirs, build),
                "{answer}"
            );
        }
        // Stock Lean's editor reads the root's old file, though its build says that the root failed.
        let old = "5:0-5:7 information: 10\n";
        let bad = says("✖ Running Main\nerror: Main.lean: bad import 'Adv.X'\n- Main");
        let failed =
            "exit code 1\n- Main\nerror: Main.lean: bad import 'Adv.X'\nerror: build failed";
        assert!(says_what_the_build_said(&bad, old, failed));
        assert!(!says_what_the_build_said(&good, old, failed));
        assert!(!says_what_the_build_said(
            &bad,
            old,
            &failed.replace("- Main", "- Adv.X")
        ));
        // What's said of a circle, which each build enters elsewhere; that there is one, both have to say.
        let circle = says(
            "✖ Running Adv.A\nerror: build cycle detected:\n  a/+Adv.B:importInfo\n✖ Running Adv.B\nerror: Adv/B.lean: bad import 'Adv.A'\n- Main",
        );
        let round = "exit code 1\n  a/+Adv.C:importInfo\n- Adv.A\n- Adv.B\n- Main\nerror: Adv/A.lean: bad import 'Adv.B'\nerror: build cycle detected:";
        assert!(says_what_the_build_said(&circle, old, round));
        assert!(!says_what_the_build_said(&circle, old, failed));
        assert!(!says_what_the_build_said(
            &circle,
            old,
            &round.replace("- Adv.B\n", "")
        ));
        let gone = says(
            "✖ Running setup-file <dir>/Probe_Main.lean\nerror: <dir>/Probe_Main.lean: imports `Adv.B`, which no library or executable of the \
             workspace has. The one that `<dir>/Adv/B.slean` holds is from an earlier build. Add `Adv.B` to a `lean_lib`, or take the import out\n\
             Some required targets logged failures:\n- setup-file <dir>/Probe_Main.lean",
        );
        assert!(refuses_what_no_library_has(&gone, "Adv.B"));
        assert!(!refuses_what_no_library_has(&gone, "Adv.A"));
        assert!(!refuses_what_no_library_has(&good, "Adv.B"));

        // Beside each other in one scenario: the root's in a step that fails, the other in the step that names it, and in no other.
        let text = "About.\n--! file Adv/B.lean\ndef b := 1\n--! file Main.lean\nimport Adv.B\n--! step bad\n--! fails\n--! edit Adv/B.lean: 1 ==> x\n\
                    --! step gone\n--! no-library Adv.B\n--! edit Adv/B.lean: x ==> 2\n";
        let s = parse(text).unwrap();
        assert_eq!(s.steps[1].no_library, ["Adv.B"]);
        let run = |of: [(&str, &str); 3]| RebuildRun {
            steps: of
                .into_iter()
                .map(|(view, text)| Seen {
                    views: [("build", build), (view, text)]
                        .into_iter()
                        .map(|(k, t)| (k.to_string(), t.to_string()))
                        .collect(),
                    ..Seen::default()
                })
                .collect(),
            usage: Usage::wall(Duration::ZERO),
        };
        let probe = "editor of `import Main`";
        let stock = run([("editor", "a"), (probe, theirs), ("editor", "b")]);
        let of = |ours| differences(&s, &stock, &run(ours), Path::new("/nonexistent"));
        assert_eq!(
            of([("editor", "a"), (probe, &good), ("editor", &gone)]),
            Vec::<String>::new()
        );
        let d = of([("editor", &gone), (probe, &gone), ("editor", "b")]);
        assert!(
            d.len() == 3 && d[2].contains("doesn't refuse an import of `Adv.B`"),
            "{d:?}"
        );
    }

    /// spec 040 FR93: a wrong value in one view of one step is one difference, naming both.
    #[test]
    fn a_stale_value_names_its_step_and_view() {
        let s = parse(TEXT).unwrap();
        let seen = |v: &[(&str, &str)]| Seen {
            views: v
                .iter()
                .map(|(k, t)| (k.to_string(), t.to_string()))
                .collect(),
            ..Seen::default()
        };
        let run = |steps| RebuildRun {
            steps,
            usage: Usage::wall(Duration::ZERO),
        };
        let stock = |v| seen(&[("build", "ok"), ("lean", v)]);
        let slean = |v, again| seen(&[("build", "ok"), ("lean", v), ("lean again", again)]);
        let reference = run(vec![stock("exit 0\n10"), stock("exit 0\n20")]);
        let nowhere = Path::new("/nonexistent");
        assert!(
            differences(
                &s,
                &reference,
                &run(vec![
                    slean("exit 0\n10", "exit 0\n10"),
                    slean("exit 0\n20", "exit 0\n20")
                ]),
                nowhere
            )
            .is_empty()
        );
        let d = differences(
            &s,
            &reference,
            &run(vec![
                slean("exit 0\n10", "exit 0\n10"),
                slean("exit 0\n20", "exit 0\n10"),
            ]),
            nowhere,
        );
        assert_eq!(d.len(), 1, "{d:?}");
        assert!(d[0].starts_with("step 1 (a := 20): lean again"), "{}", d[0]);
        // A crash of stock Lean's checker is no answer to match, one of slean's is a difference.
        let checked = |exit| run(vec![seen(&[("leanchecker of `import A`", exit)])]);
        let against =
            |theirs, ours| differences(&s, &checked(theirs), &checked(ours), nowhere).len();
        assert_eq!(against("exit code 139\n", "exit code 0\n"), 0);
        assert_eq!(against("exit code 0\n", "exit code 139\n"), 1);
        assert_eq!(against("exit code 139\n", "killed by signal 11\n"), 1);
        assert_eq!(against("exit code 1\n", "exit code 0\n"), 1);
    }

    /// spec 040 FR93, spec 006 FR20: a file of the workspace is named as the scenario names it, whatever separator the system has; and what the editor
    /// says of a build that failed is told on Windows as elsewhere.
    #[test]
    fn a_run_names_files_as_the_scenario_does() {
        assert_eq!(in_scenario("<dir>/Adv/A.lean"), "Adv/A.lean");
        assert_eq!(in_scenario("Adv/A.lean"), "Adv/A.lean");
        if cfg!(windows) {
            assert_eq!(in_scenario(r"<dir>\Adv\A.lean"), "Adv/A.lean");
        }
        for (lake, file) in [
            ("/bin/lake", "<dir>/Probe_Main.lean"),
            (r"\bin\lake.exe", r"<dir>\Probe_Main.lean"),
        ] {
            let answer = format!(
                "0:0-1:0 error: `<toolchain>{lake} setup-file {file} -` failed:\n\nstderr:\n✖ Building Adv.A\nerror: Adv/A.lean:1:0: x\n✖ Running setup-file {file}\nFailed to build module dependencies.\n"
            );
            let said: Vec<&str> = failed_before(&answer)
                .expect("a build that failed")
                .collect();
            assert_eq!(said, ["error: Adv/A.lean:1:0: x"]);
        }
        let sep = std::path::MAIN_SEPARATOR;
        let own = [
            process_directory().as_str(),
            Form::Olean.directory(),
            "a",
            "w",
        ]
        .join(&sep.to_string());
        let own = format!("{sep}runs{sep}{own}");
        let theirs = as_of_one_place(&own, Form::Olean.directory());
        assert_eq!(
            theirs,
            format!("{sep}runs{sep}0000000000{sep}{STOCK}{sep}a{sep}w")
        );
        assert_eq!(theirs.len(), own.len());
        let real = crate::normalize::real_path(&std::env::temp_dir()).unwrap();
        assert!(!real.to_string_lossy().starts_with(r"\\?\"), "{real:?}");
    }

    /// spec 040 FR93: a module that had a process of its own shared nothing with the others. The scenario names it, and
    /// names none that did share.
    #[test]
    fn a_module_with_a_process_of_its_own_is_named() {
        let named = TEXT.replace("--! step a :=", "--! alone Adv/A.lean\n--! step a :=");
        let (unnamed, named) = (parse(TEXT).unwrap(), parse(&named).unwrap());
        assert_eq!(named.alone, BTreeSet::from(["Adv/A.lean".to_string()]));
        let run = |alone: &[&str]| RebuildRun {
            steps: vec![Seen {
                alone: alone
                    .iter()
                    .map(|f| (f.to_string(), "why".to_string()))
                    .collect(),
                ..Seen::default()
            }],
            usage: Usage::wall(Duration::ZERO),
        };
        let told = |s: &Scenario, alone: &[&str]| {
            differences(s, &run(&[]), &run(alone), Path::new("/nonexistent"))
        };
        assert!(told(&unnamed, &[]).is_empty());
        assert!(told(&named, &["Adv/A.lean"]).is_empty());
        let d = told(&unnamed, &["Adv/A.lean"]);
        assert!(
            d.len() == 1 && d[0].starts_with("the first build: Adv/A.lean had a process"),
            "{d:?}"
        );
        let d = told(&named, &[]);
        assert!(
            d.len() == 1 && d[0].starts_with("Adv/A.lean never had"),
            "{d:?}"
        );
        // (a file that isn't there, or one named after the first step)
        assert!(parse(&TEXT.replace("--! step a :=", "--! alone B.lean\n--! step a :=")).is_err());
        assert!(parse(&format!("{TEXT}--! alone Adv/B.lean\n")).is_err());
    }
}
