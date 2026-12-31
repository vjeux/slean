//! spec 043 FR34: `cargo xtask skip-cases`: small edits that add something to a module, and whether the one above it is
//! kept.
//!
//! Each file `tests/skip/*.cases` has many: a description, then markers at the start of a line:
//!
//! - `--! case TITLE`: a case begins;
//! - `--! kept`, `--! runs`, `--! needn't` or `--! varies`: what comes of its last module after the edit. It's kept; it runs again, and stock Lean makes another
//!   one then; it runs again though stock Lean makes the same, which costs time and nothing else; or it's kept, and stock Lean makes another one in each run,
//!   edited or not, so that nobody can tell by its files whether that was right: then the builds go on without an error;
//! - `--! file M.lean`: the lines up to the next marker are the text of the module `M`. The modules come in the order of their imports, and the last
//!   one loads them all;
//! - `--! then`: the edit begins. `--! more M.lean`: the lines stand at the end of `M` besides; `--! more N M.lean`: they stand there `N` times, each
//!   `#` replaced by 0 to `N` − 1; `--! file M.lean`: `M`'s new text.
//!
//! slean and stock Lean each build the modules, and once more after the edit. The last module's record of its first run
//! says whether `lake build` would have run it again ([`slean_pack::changes::why_again`]). It has to be what the case
//! says; and one that's kept has to come out as it was, its files and what it says, by stock Lean and by slean.
//!
//! Then `lake build` itself does it: it builds the case's modules, once more after the edit, and once more when that's taken back. It has to keep the last
//! one after the edit, or run it again, as the case says, and each file has to be what a build from nothing gives, and what it was before. All of that a
//! second time where the build writes Lake's artifact cache, which then has each module by its inputs as they are; and once more where one process makes
//! both builds behind the edit, a script of the project's. Where modules stand between the edited one and the last, the project is built over them in one
//! pack, too, as an install leaves a package's, with the edited one in the workspace.
//!
//! The runs of a `lake build` share a process, and an import that one of them made goes to the others. So the project
//! `tests/skip/together` is built, whose modules have a few imports among them, and each module's record from there has
//! to have all that the module asks in a process of its own.

use crate::skip_replay::{How, at, calls_in, compare, names_in, names_under};
use crate::util::{Args, par_map, repo_root};
use slean_base::hash::table::FxHashSet;
use slean_base::names::{self, Name};
use slean_base::record::{Id, Record};
use slean_oracle::process::{self, Exit, Spec};
use slean_oracle::toolchain::clean_env;
use slean_pack::calls::Callers;
use slean_pack::{changes, lake_traces};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

pub const USAGE: &str = "  skip-cases [--toolchain DIR] [--stock DIR] [--filter TEXT] [--jobs N] [--blind]
      Whether a module above an edit that adds something is kept where it's right, and only there (spec 043 FR34):
      the cases of tests/skip, by slean's toolchain (default target/slean-toolchain) and by stock Lean's (default
      LEAN_SYSROOT). --filter: those whose titles have TEXT, or the file TEXT. --blind: judges by empty records, so that it has to find
      modules kept wrongly.
";

/// How often stock Lean runs a module again that's said to vary by itself, until it says something else ([`Comes::Varies`]); and how often slean's Lake builds it to see. (Once was too few: on
/// Dec 30, 2026, three of five checks were wrong by that, two beside others and one alone.)
const TRIES: usize = 20;
/// Such a module came out as before, so nothing could be found.
const SAME: &str = "it says the same each time, so it shows nothing";

/// What comes of the last module.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Comes {
    Kept,
    Runs,
    Neednt,
    Varies,
}

/// The modules' texts, by their files, in the order of their imports.
type Files = Vec<(String, String)>;

#[derive(Debug)]
struct Case {
    title: String,
    comes: Comes,
    before: Files,
    after: Files,
}

/// The cases of a file.
fn parse(text: &str) -> Result<Vec<Case>, String> {
    let mut all: Vec<Case> = Vec::new();
    // which text the lines go to: of the edit, and which module's
    let mut to: Option<(bool, usize)> = None;
    let mut then = false;
    let mut times: Vec<(usize, usize, usize)> = Vec::new();
    let place = |files: &Files, name: &str| files.iter().position(|(f, _)| f == name);
    for (n, line) in text.split_inclusive('\n').enumerate() {
        let wrong = |what: &str| format!("line {}: {what}: {}", n + 1, line.trim_end());
        let Some(mark) = line.strip_prefix("--! ").map(str::trim_end) else {
            if let (Some((edit, i)), Some(case)) = (to, all.last_mut()) {
                let files = if edit {
                    &mut case.after
                } else {
                    &mut case.before
                };
                files[i].1.push_str(line);
            }
            continue;
        };
        if let Some(title) = mark.strip_prefix("case ") {
            repeat(&mut all, &mut times);
            all.push(Case {
                title: title.to_string(),
                comes: Comes::Kept,
                before: Vec::new(),
                after: Vec::new(),
            });
            (to, then) = (None, false);
            continue;
        }
        let case = all.last_mut().ok_or_else(|| wrong("no case yet"))?;
        match mark {
            "kept" => case.comes = Comes::Kept,
            "runs" => case.comes = Comes::Runs,
            "needn't" => case.comes = Comes::Neednt,
            "varies" => case.comes = Comes::Varies,
            "then" => {
                (to, then) = (None, true);
                case.after = case.before.clone();
            }
            mark => match mark.split(' ').collect::<Vec<_>>()[..] {
                ["file", name] if !then => {
                    case.before.push((name.to_string(), String::new()));
                    to = Some((false, case.before.len() - 1));
                }
                [what, ref number @ .., name] if then => {
                    let i = place(&case.after, name).ok_or_else(|| wrong("no such module"))?;
                    match (what, number) {
                        ("file", []) => case.after[i].1.clear(),
                        ("more", []) => {}
                        ("more", [n]) => {
                            let n = n.parse().map_err(|_| wrong("no number"))?;
                            times.push((i, case.after[i].1.len(), n));
                        }
                        _ => return Err(wrong("no such mark")),
                    }
                    to = Some((true, i));
                }
                _ => return Err(wrong("no such mark")),
            },
        }
    }
    repeat(&mut all, &mut times);
    let bad = |c: &&Case| {
        c.before.len() < 2
            || c.before == c.after
            || !c.after.ends_with(&c.before[c.before.len().max(1) - 1..])
    };
    match all.iter().find(bad) {
        Some(c) => Err(format!(
            "`{}`: a case has two modules or more, and an edit of another one than the last",
            c.title
        )),
        None => Ok(all),
    }
}

/// Writes the lines of the last case that stand somewhere `times`, by the module and where they begin there.
fn repeat(all: &mut [Case], times: &mut Vec<(usize, usize, usize)>) {
    for (i, from, n) in times.drain(..) {
        if let Some(case) = all.last_mut() {
            let lines = case.after[i].1.split_off(from);
            let all: String = (0..n).map(|k| lines.replace('#', &k.to_string())).collect();
            case.after[i].1.push_str(&all);
        }
    }
}

/// What a module's run left: how it ended, what it said, and its files.
#[derive(PartialEq)]
struct Left {
    built: bool,
    said: String,
    files: BTreeMap<String, Vec<u8>>,
}

/// One of the two Leans in a case's directory.
struct Side {
    lean: PathBuf,
    dir: PathBuf,
    is_slean: bool,
}

impl Side {
    /// A `lean` in the directory, with the variables that each module's gets.
    fn a_lean(&self) -> Spec {
        let spec = clean_env(Spec::new(&self.lean, &self.dir))
            .env("LEAN_PATH", &self.dir)
            .env("LEAN_NUM_THREADS", "2");
        match self.is_slean {
            true => spec.env("SLEAN_DEBUG", "asked"),
            false => spec,
        }
    }

    /// Runs the module of the file `name`.
    fn run(&self, name: &str) -> Result<Left, String> {
        let stem = name.trim_end_matches(".lean");
        let file = |x: &str| format!("{stem}.{x}");
        let module = file(if self.is_slean { "slean" } else { "olean" });
        let spec = self
            .a_lean()
            .args(["-R", ".", "-o", &module, "-i", &file("ilean")])
            .args(["-c", &file("c"), &format!("./{name}")]);
        const LEANS: [&str; 6] = ["olean", "olean.server", "olean.private", "ir", "ilean", "c"];
        for f in LEANS.into_iter().chain(["slean", "asked"]) {
            let _ = std::fs::remove_file(self.dir.join(file(f)));
        }
        let log = self.dir.join(file("log"));
        let built = match process::run(&spec, &log)?.exit {
            Exit::Code(0) => true,
            Exit::Code(1) => false,
            exit => return Err(at(&self.dir.join(name), exit)),
        };
        let said = std::fs::read_to_string(&log).map_err(|e| at(&log, e))?;
        let mut files = BTreeMap::new();
        for f in LEANS {
            if let Ok(bytes) = std::fs::read(self.dir.join(file(f))) {
                files.insert(f.to_string(), bytes);
            }
        }
        if self.is_slean && built {
            let pack = self.dir.join(&module);
            let id = slean_pack::install::open(&pack).map_err(|e| at(&pack, format!("{e:?}")))?;
            files.insert("slean".to_string(), id.content_id.to_vec());
        }
        Ok(Left { built, said, files })
    }

    fn write(&self, files: &Files) -> Result<(), String> {
        files.iter().try_for_each(|(name, text)| {
            let file = self.dir.join(name);
            std::fs::write(&file, text).map_err(|e| at(&file, e))
        })
    }
}

/// How `now` isn't what `before` was.
fn differs(before: &Left, now: &Left) -> Option<String> {
    let names = before.files.keys().chain(now.files.keys());
    let file = names
        .into_iter()
        .find(|f| before.files.get(*f) != now.files.get(*f));
    match file {
        _ if before.said != now.said => Some(format!("it says\n{}for\n{}", now.said, before.said)),
        Some(f) => Some(format!("its .{f} is another")),
        None => (before.built != now.built).then(|| "it builds, or doesn't".to_string()),
    }
}

/// Whether slean gives a program the file at `path`, one of a module's, where the disk has none of that name.
pub(crate) fn is_served(path: &Path) -> bool {
    slean_pack::adapter::held_part_pack(path).is_some()
}

/// Why the last module of the case, which slean has built in `slean`'s directory, runs again after the edit, if it
/// does.
fn why_again(
    case: &Case,
    slean: &Side,
    library: &FxHashSet<u64>,
    blind: bool,
) -> Result<Option<String>, String> {
    let (last, _) = case.before.last().ok_or("no module")?;
    let asked = slean.dir.join(last).with_extension("asked");
    let record = match std::fs::read(&asked) {
        _ if blind => Record::default(),
        Ok(bytes) => {
            let record: Option<Record> = Record::from_bytes(&bytes);
            record.ok_or_else(|| at(&asked, "no record"))?.in_short()
        }
        Err(_) => return Ok(Some("it didn't build".to_string())),
    };
    let first = |name: &str| slean.dir.join(name).with_extension("first");
    let below = &case.after[..case.after.len() - 1];
    for (name, _) in below {
        let pack = slean.dir.join(name).with_extension("slean");
        std::fs::copy(&pack, first(name)).map_err(|e| at(&pack, e))?;
    }
    slean.write(&case.after)?;
    let mut changed: Vec<(u64, How)> = Vec::new();
    // which module has which names, before or now
    let mut has: Vec<FxHashSet<u64>> = Vec::new();
    let mut callers = Callers::default();
    for (name, _) in below {
        let ran = slean.run(name)?;
        if !ran.built {
            return Err(format!("slean doesn't take the edit: {name}: {}", ran.said));
        }
        let (old, new) = (first(name), slean.dir.join(name).with_extension("slean"));
        let its = [names_in(&old)?, names_in(&new)?];
        has.push(its.into_iter().flatten().flatten().collect());
        callers.add(&calls_in(&new)?);
        let module: Name = names::printed(name.trim_end_matches(".lean")).collect();
        changed.push((module.lean_hash(), compare(&old, &new)?));
    }
    let elsewhere = |name: u64, i: usize| {
        let others = has.iter().enumerate().filter(|(k, _)| *k != i);
        library.contains(&name) || others.into_iter().any(|(_, names)| names.contains(&name))
    };
    // (one that's as it was adds nothing, and its names count as another module's)
    let below = changed.iter().map(|(module, how)| (*module, how.as_ref()));
    // (the library's own code names no module's functions)
    let comes_to = |given: &BTreeSet<Id>, changed: &_| {
        let is_it = |f| given.contains(&Id::of(f)) || library.contains(&f);
        Some(callers.back_from(changed, is_it).is_err())
    };
    let given = slean.a_lean();
    let moved = || record.moved(&slean.dir, &|name| given.variable(name), &is_served);
    Ok(changes::why_again(&record, below, elsewhere, comes_to).or_else(moved))
}

/// What's wrong with the case, if something is.
fn wrong(
    case: &Case,
    sides: [Side; 2],
    library: &FxHashSet<u64>,
    blind: bool,
) -> Result<Option<String>, String> {
    let (last, _) = case.before.last().ok_or("no module")?;
    let mut came = Vec::new();
    let mut why = None;
    // (stock Lean can say something else in each run of one file, its heartbeats: then it doesn't show what the edit does, and the module has to run)
    let mut varies = false;
    for side in &sides {
        std::fs::create_dir_all(&side.dir).map_err(|e| at(&side.dir, e))?;
        side.write(&case.before)?;
        let mut before = None;
        for (name, _) in &case.before {
            let ran = side.run(name)?;
            if !ran.built && name != last {
                return Err(format!("{name} doesn't build as it is: {}", ran.said));
            }
            before = Some(ran);
        }
        if side.is_slean {
            why = why_again(case, side, library, blind)?;
        } else {
            side.write(&case.after)?;
            for (name, _) in &case.after[..case.after.len() - 1] {
                let ran = side.run(name)?;
                if !ran.built {
                    return Err(format!(
                        "stock Lean doesn't take the edit: {name}: {}",
                        ran.said
                    ));
                }
            }
        }
        let now = side.run(last)?;
        came.push(differs(&before.ok_or("no module")?, &now));
        if !side.is_slean {
            // (tasks that race may come in the same order twice, on a busy machine or by chance)
            let again = if case.comes == Comes::Varies {
                TRIES
            } else {
                1
            };
            for _ in 0..again {
                varies = varies || differs(&now, &side.run(last)?).is_some();
                if varies {
                    break;
                }
            }
        }
    }
    let [stock, slean] = &came[..] else {
        return Err("two Leans".to_string());
    };
    match (varies, case.comes, &why) {
        (true, Comes::Varies, None) => return Ok(None),
        (_, Comes::Varies, Some(why)) => {
            return Ok(Some(format!("it runs again, and it needn't: {why}")));
        }
        (false, Comes::Varies, None) => {
            let same = "stock Lean says the same in both runs of it, so it shows nothing";
            return Ok(Some(same.to_string()));
        }
        (true, _, None) => {
            let kept = "KEPT WRONGLY: stock Lean says something else in each run of it";
            return Ok(Some(kept.to_string()));
        }
        (true, _, Some(_)) => return Ok(None),
        (false, ..) => {}
    }
    // (one that runs again can say something else in slean each time, its heartbeats: whether it had to run, stock Lean
    // says)
    let how = match why {
        None => stock.as_ref().or(slean.as_ref()),
        Some(_) => stock.as_ref(),
    };
    Ok(match (&why, how, case.comes) {
        (None, Some(how), _) => Some(format!("KEPT WRONGLY: {how}")),
        (None, None, Comes::Kept)
        | (Some(_), None, Comes::Neednt)
        | (Some(_), Some(_), Comes::Runs) => None,
        (None, None, _) => Some("it's kept now, and rightly: write `--! kept`".to_string()),
        (Some(why), None, Comes::Runs) => Some(format!(
            "it's the same in stock Lean, so it shows nothing; it runs again, by {why}"
        )),
        (Some(why), None, _) => Some(format!("it runs again, and it needn't: {why}")),
        (Some(why), Some(how), _) => Some(format!(
            "it runs again, by {why}, and it has to: write `--! runs`. {how}"
        )),
    })
}

/// What a build in a project's directory left.
pub(crate) struct Build {
    pub built: bool,
    pub said: String,
    /// Why which modules ran again.
    pub why: String,
    files: BTreeMap<String, Vec<u8>>,
}

/// A package: its name, its library's name, the modules that that has, by their roots, and the packages that it requires, each by its name and its directory.
pub(crate) struct Package<'a> {
    pub name: &'a str,
    pub lib: &'a str,
    pub roots: &'a [String],
    pub requires: &'a [(&'a str, String)],
    /// Whether its builds write Lake's artifact cache, and if they do, whether each module gets all of its files back from there (`restoreAllArtifacts`).
    pub cache: Option<bool>,
    /// A directory that the library `needs`, if it does.
    pub needs: Option<&'a str>,
}

impl Package<'_> {
    pub(crate) fn lakefile(&self) -> String {
        let cache = self
            .cache
            .map(|all| format!("enableArtifactCache = true\nrestoreAllArtifacts = {all}\n"));
        let roots: Vec<String> = self.roots.iter().map(|m| format!("\"{m}\"")).collect();
        let requires = (self.requires.iter())
            .map(|(name, dir)| format!("\n[[require]]\nname = \"{name}\"\npath = \"{dir}\"\n"));
        let Package { name, lib, .. } = self;
        let needs = self.needs.map(|dir| {
            format!("needs = [\"needed\"]\n\n[[input_dir]]\nname = \"needed\"\npath = \"{dir}\"\ntext = true\n")
        });
        format!(
            "name = \"{name}\"\ndefaultTargets = [\"{lib}\"]\nallowImportAll = true\n{}\n[[lean_lib]]\nname = \"{lib}\"\nroots = [{}]\n{}{}",
            cache.unwrap_or_default(),
            roots.join(", "),
            needs.unwrap_or_default(),
            requires.collect::<String>()
        )
    }
}

/// Each module that would stay is built, or none (which `lake build` does now and then, by chance).
const AGAIN: &str = "all-again";
const NEVER: &str = "none-again";

/// What the script of [`lakefile_in_lean`] says before each of its builds.
const NEXT: &str = "--- the next build";

/// The lakefile of `of` in Lean, with a script that builds it several times in one process: each argument is a directory whose files it puts in the
/// place of the project's before it builds. (In the directory that the library needs there's nothing else then.)
pub(crate) fn lakefile_in_lean(of: &Package<'_>) -> String {
    let cache = (of.cache)
        .map(|all| format!("\n  enableArtifactCache := true\n  restoreAllArtifacts := {all}"))
        .unwrap_or_default();
    let roots: Vec<String> = of.roots.iter().map(|m| format!("`{m}")).collect();
    let requires = (of.requires.iter())
        .map(|(name, dir)| format!("require «{name}» from \"{dir}\"\n"))
        .collect::<String>();
    let Package { name, lib, .. } = of;
    let dir = of.needs.unwrap_or("nothing");
    let (needed, needs) = match of.needs {
        Some(dir) => (
            format!("input_dir needed where\n  path := \"{dir}\"\n  text := true\n"),
            "\n  needs := #[needed]",
        ),
        None => (String::new(), ""),
    };
    format!(
        "import Lake
open Lake DSL System

package «{name}» where
  allowImportAll := true{cache}

{requires}
{needed}
@[default_target]
lean_lib «{lib}» where
  roots := #[{}]{needs}

script builds (dirs) do
  let some lib ← findLeanLib? `{lib} | return 1
  let mut built := true
  for dir in dirs do
    IO.eprintln \"{NEXT}\"
    for file in ← FilePath.walkDir dir do
      unless ← file.isDir do
        let to : FilePath := (file.toString.drop (dir.length + 1)).toString
        let text ← IO.FS.readFile file
        let is_so ← if ← to.pathExists then pure ((← IO.FS.readFile to) == text) else pure false
        unless is_so do
          IO.FS.writeFile to text
    if ← FilePath.pathExists \"{dir}\" then
      for file in ← FilePath.walkDir \"{dir}\" do
        unless ← (FilePath.mk dir / file).pathExists do
          IO.FS.removeFile file
    built ← try discard <| runBuild lib.leanArts.fetch; pure true catch _ => pure false
  return if built then 0 else 1
",
        roots.join(", ")
    )
}

impl Build {
    /// Builds the project in `dir` with the toolchain at `slean`, and says so in the files `what.log` and `what.asked`. `cache`: Lake's artifact cache,
    /// where the project has one.
    pub(crate) fn run(
        slean: &Path,
        dir: &Path,
        what: &str,
        cache: Option<PathBuf>,
    ) -> Result<Build, String> {
        let args = ["build", "--no-ansi"];
        Build::with(slean, dir, what, cache, &args)
    }

    /// The same, of the module `of` alone and what it imports.
    pub(crate) fn run_of(
        slean: &Path,
        dir: &Path,
        what: &str,
        cache: Option<PathBuf>,
        of: &str,
    ) -> Result<Build, String> {
        let args = ["build", "--no-ansi", of];
        Build::with(slean, dir, what, cache, &args)
    }

    /// The same by one process that builds once for each of `dirs`, with the files that are there in the project's place ([`lakefile_in_lean`]). What it
    /// says is the last build's.
    pub(crate) fn run_each(
        slean: &Path,
        dir: &Path,
        what: &str,
        cache: Option<PathBuf>,
        dirs: &[&str],
    ) -> Result<Build, String> {
        let args = [&["run", "builds"], dirs].concat();
        let mut its = Build::with(slean, dir, what, cache, &args)?;
        let builds: Vec<&str> = its.said.split(NEXT).collect();
        if builds.len() != dirs.len() + 1 {
            return Err(at(dir, format!("{} builds: {}", dirs.len(), its.said)));
        }
        its.said = builds.last().copied().unwrap_or_default().to_string();
        Ok(its)
    }

    fn with(
        slean: &Path,
        dir: &Path,
        what: &str,
        cache: Option<PathBuf>,
        args: &[&str],
    ) -> Result<Build, String> {
        let [log, why] = ["log", "asked"].map(|kind| dir.join(format!("{what}.{kind}")));
        let lake = Build::lake(slean, dir, cache, args);
        let lake = lake.env("SLEAN_LOG", format!("asked={}", why.display()));
        Build::ran_as(&lake, dir, &log, &why)
    }

    /// The same, in which each module that would stay is built all the same, to see if that's right ([`AGAIN`]).
    fn again(slean: &Path, dir: &Path, what: &str) -> Result<Build, String> {
        let [log, why] = ["log", "asked"].map(|kind| dir.join(format!("{what}.{kind}")));
        let lake = Build::lake(slean, dir, None, &["build", "--no-ansi"]);
        let lake = lake.env("SLEAN_LOG", format!("asked={}", why.display()));
        Build::ran_as(&lake.env("SLEAN_DEBUG", AGAIN), dir, &log, &why)
    }

    /// What `lake` makes of the project in `dir`, which says what it does in `log`, and why in `why`.
    fn ran_as(lake: &Spec, dir: &Path, log: &Path, why: &Path) -> Result<Build, String> {
        let _ = std::fs::remove_file(why);
        let built = match process::run(lake, log)?.exit {
            Exit::Code(0) => true,
            Exit::Code(1) => false,
            exit => return Err(at(log, exit)),
        };
        Ok(Build {
            built,
            said: std::fs::read_to_string(log).map_err(|e| at(log, e))?,
            why: std::fs::read_to_string(why).unwrap_or_default(),
            files: outputs(dir)?,
        })
    }

    /// The same, which is stopped after `limit` if it isn't through. What was just being made is there under a name of its own then, and stays for an hour
    /// (`slean_pack::made_of::clear`): the names of that.
    pub(crate) fn stopped(
        slean: &Path,
        dir: &Path,
        cache: Option<PathBuf>,
        limit: std::time::Duration,
    ) -> Result<BTreeSet<String>, String> {
        let args = ["build", "--no-ansi"];
        let mut lake = process::spawn_piped(&Build::lake(slean, dir, cache, &args))?;
        process::end_piped(&mut lake, limit);
        in_the_making(dir)
    }

    /// Without the files `left`, which another build left.
    pub(crate) fn without(mut self, left: &BTreeSet<String>) -> Build {
        self.files.retain(|f, _| !left.contains(f));
        self
    }

    /// What it says otherwise than `new`, a build of the same files from nothing: whether it ends well, which modules fail, and each module's messages. For one in
    /// whose directory stock Lake has built, too: some of its modules are stock Lean's files then. With Lake's artifact cache a module that comes out of that
    /// says nothing (stock Lake's neither), so some messages can be missing then.
    pub(crate) fn says_otherwise(&self, new: &Build, with_cache: bool) -> Option<String> {
        use crate::corpus::compare::{lean_result, normalize_log};
        let of = |build: &Build| {
            let log = normalize_log(&build.said, &[]);
            let mut said: Vec<String> = log.blocks.iter().filter_map(|b| lean_result(b)).collect();
            said.sort();
            // (which targets: a script's build doesn't say how it ended)
            let mut failed = log.summary;
            failed.retain(|l| l.starts_with("- "));
            (build.built, failed, said)
        };
        let (its, mut new) = (of(self), of(new));
        if with_cache {
            new.2.retain(|m| m.starts_with('✖') || its.2.contains(m));
        }
        (its != new).then(|| format!("it says {its:#?}, and from nothing: {new:#?}"))
    }

    /// Both without the files of the package `name` that only one of them has: `self` was built over that package's pack, and `new` built its modules.
    pub(crate) fn over_a_pack(&mut self, new: &mut Build, name: &str) {
        let of_it = |f: &String| f.starts_with(&format!("{name}/"));
        let both = |f: &String, of: &Build| !of_it(f) || of.files.contains_key(f);
        self.files.retain(|f, _| both(f, new));
        new.files.retain(|f, _| both(f, self));
    }

    fn lake(slean: &Path, dir: &Path, cache: Option<PathBuf>, args: &[&str]) -> Spec {
        let lake = clean_env(Spec::new(slean.join("bin/lake"), dir))
            .env("SLEAN_CDN", "0")
            .env("SLEAN_DEBUG", NEVER)
            .env("LEAN_NUM_THREADS", "2")
            // (a panic's message has the addresses otherwise)
            .env("LEAN_BACKTRACE", "0");
        // (behind the command, before a script's own arguments)
        let lake = match cache {
            Some(cache) => lake.args(&args[..1]).env("LAKE_CACHE_DIR", cache),
            None => lake.args(&args[..1]).arg("--no-cache"),
        };
        lake.args(&args[1..])
    }

    /// Whether the module `m`, by its path, ran.
    fn ran(&self, m: &str) -> bool {
        let line = format!("Built {} ", m.replace('/', "."));
        self.said.lines().any(|l| l.contains(&line))
    }

    /// How it isn't what `new` left, a build of the same files from nothing, or before anything changed; `modules` are the project's, by their paths. A
    /// module that ran in both is left out unless it's `all`: whatever it says of the clock, of its count or of where its code lies is another each time.
    pub(crate) fn differs(&self, new: &Build, modules: &[String], all: bool) -> Option<String> {
        if self.built != new.built {
            return Some(format!(
                "it builds: {}, and from nothing: {}:\n{}\n{}",
                self.built, new.built, self.said, new.said
            ));
        }
        // (one that failed leaves what it had made before)
        let mut files: BTreeSet<&String> = new.files.keys().collect();
        if self.built {
            files.extend(self.files.keys());
        }
        let ran_in_both = |f: &str| {
            let is_its = |m: &&String| {
                let its = |d| f.split_once(d)?.1.strip_prefix(m.as_str());
                ["lib/lean/", "ir/"]
                    .into_iter()
                    .filter_map(its)
                    .any(|end| end.starts_with('.'))
            };
            let its = modules.iter().find(is_its);
            its.is_some_and(|m| self.ran(m) && new.ran(m))
        };
        let is_another = |f: &&&String| {
            let [a, z] = [self, new].map(|build| build.files.get(**f));
            // (a module out of Lake's artifact cache has a trace without its inputs' names, and without what its run said)
            let of_cache = |says: Option<&Vec<u8>>| {
                says.and_then(|s| trace_of(s))
                    .is_some_and(|(_, of_cache)| of_cache)
            };
            let same = match f.ends_with(".trace") && (of_cache(a) || of_cache(z)) {
                true => [a, z]
                    .map(|s| s.and_then(|s| trace_of(s)))
                    .map(|t| t.map(|(is, _)| is)),
                false => [a, z].map(|s| s.cloned()),
            };
            same[0] != same[1] && (all || !ran_in_both(f))
        };
        files
            .iter()
            .find(is_another)
            .map(|f| format!("{f} is another"))
    }
}

/// The packages beside the project in `dir`: the directories there that have a lakefile.
pub(crate) fn beside(dir: &Path) -> Vec<PathBuf> {
    let all = std::fs::read_dir(dir).into_iter().flatten().flatten();
    let mut all: Vec<PathBuf> = (all.map(|e| e.path()))
        .filter(|p| p.join("lakefile.toml").is_file())
        .collect();
    all.sort();
    all
}

/// What the builds of the project in `dir` have left there, and beside it in its packages, each file of these behind the package's name.
fn outputs(dir: &Path) -> Result<BTreeMap<String, Vec<u8>>, String> {
    let mut all = crate::incr_lake::outputs(dir)?;
    for package in beside(dir) {
        let name = package
            .file_name()
            .unwrap_or_default()
            .display()
            .to_string();
        let its = crate::incr_lake::outputs(&package)?.into_iter();
        all.extend(its.map(|(f, says)| (format!("{name}/{f}"), says)));
    }
    Ok(all)
}

/// The files of the project's modules in `dir` that are in the making, or were when their build was stopped: a module's old pack among them, which is
/// aside while the new one is made (`X.slean.last`). A build that's stopped right after it has put the new one in place leaves that; nobody goes by it, and the
/// module's next build takes it away. (1.29.0 of Lean 4.34.1: one of 1,287 builds.)
fn in_the_making(dir: &Path) -> Result<BTreeSet<String>, String> {
    let mut files = outputs(dir)?;
    files.retain(|f, _| slean_pack::made_of::is_in_the_making(f) || f.ends_with(".slean.last"));
    Ok(files.into_keys().collect())
}

/// What the trace `says` of its module: of which inputs it is, and its outputs; and whether Lake wrote it for a module that it took out of its artifact
/// cache. None of what isn't one.
fn trace_of(says: &[u8]) -> Option<(Vec<u8>, bool)> {
    let trace: serde_json::Value = serde_json::from_slice(says).ok()?;
    let is = format!("{} {}", trace.get("depHash")?, trace.get("outputs")?);
    Some((is.into_bytes(), trace["synthetic"] == true))
}

/// What Lake's artifact cache in `cache` hasn't got of the modules whose traces are among `files`, if something.
fn missing_in(cache: &Path, files: &BTreeMap<String, Vec<u8>>) -> Result<Option<String>, String> {
    let mut there = Vec::new();
    crate::util::walk(cache, &mut there);
    let name = |f: &Path| f.file_name().map(|n| n.to_string_lossy().into_owned());
    let names: BTreeSet<String> = there.iter().filter_map(|f| name(f)).collect();
    for (file, says) in files.iter().filter(|(f, _)| f.ends_with(".trace")) {
        let trace: serde_json::Value = serde_json::from_slice(says).map_err(|e| at(cache, e))?;
        let (Some(inputs), outputs) = (trace["depHash"].as_str(), &trace["outputs"]) else {
            continue;
        };
        let is_its = |f: &&PathBuf| {
            let name = name(f).unwrap_or_default();
            name.starts_with(&format!("{inputs}.slean-")) && name.ends_with(".json")
        };
        let Some(entry) = there.iter().find(is_its) else {
            return Ok(Some(format!("{file} is of {inputs}, which has no entry")));
        };
        let says = std::fs::read(entry).map_err(|e| at(entry, e))?;
        let says: serde_json::Value = serde_json::from_slice(&says).map_err(|e| at(entry, e))?;
        if says["data"] != *outputs {
            return Ok(Some(format!("{file} has {outputs}, its entry {says}")));
        }
        if !names.iter().any(|n| n.ends_with(".slean")) {
            return Ok(Some("no module".to_string()));
        }
    }
    Ok(None)
}

/// What's wrong with the case where `lake build` decides, in `dir`, if something is. `cache`: as in [`lakefile`].
fn wrong_in_lake(
    case: &Case,
    slean: &Path,
    dir: &Path,
    cache: Option<bool>,
) -> Result<Option<String>, String> {
    let modules: Vec<String> = (case.before.iter())
        .map(|(name, _)| name.trim_end_matches(".lean").to_string())
        .collect();
    std::fs::create_dir_all(dir).map_err(|e| at(dir, e))?;
    let package = Package {
        name: "case",
        lib: "Case",
        roots: &modules,
        requires: &[],
        cache,
        needs: None,
    };
    std::fs::write(dir.join("lakefile.toml"), package.lakefile()).map_err(|e| at(dir, e))?;
    let [lake, cached] = [".lake", "cache"].map(|d| dir.join(d));
    let build = |what: &str, files: &Files| {
        files.iter().try_for_each(|(name, text)| {
            let file = dir.join(name);
            std::fs::write(&file, text).map_err(|e| at(&file, e))
        })?;
        Build::run(slean, dir, what, cache.map(|_| cached.clone()))
    };
    let before = build("before", &case.before)?;
    let after = build("after", &case.after)?;
    let missing = match cache {
        Some(_) if after.built => missing_in(&cached, &after.files)?,
        _ => None,
    };
    let back = build("back", &case.before)?;
    for (d, to) in [(&lake, "kept"), (&cached, "kept-cache")] {
        match std::fs::rename(d, dir.join(to)) {
            Err(e) if e.kind() != std::io::ErrorKind::NotFound => return Err(at(d, e)),
            _ => {}
        }
    }
    let new = build("new", &case.after)?;
    let of_last = format!("{}.slean: ", modules.last().ok_or("no module")?);
    let line = (after.why.lines()).find_map(|l| Some(l.split_once(&of_last)?.1.to_string()));
    let is_kept = line.as_deref() == Some("stays");
    let wrong = (after.differs(&new, &modules, false))
        .map(|how| format!("beside a build from nothing: {how}"))
        .or_else(|| {
            let another = back.differs(&before, &modules, false);
            another.map(|how| format!("beside what it was, once the edit is taken back: {how}"))
        })
        .or_else(|| missing.map(|what| format!("in Lake's artifact cache: {what}")));
    let how = line.unwrap_or_else(|| "(nothing)".to_string());
    Ok(match (wrong, is_kept, case.comes) {
        // (a build from nothing says something else each time)
        (_, true, Comes::Varies) => None,
        (Some(what), _, _) => Some(format!(
            "WRONG IN LAKE'S BUILD, which says of it: {how}. {what}"
        )),
        (None, false, Comes::Kept | Comes::Varies) => {
            Some(format!("Lake runs it again, and it needn't: {how}"))
        }
        // (one that runs again by itself can be kept here, and rightly: Lake has the sources in another directory)
        (None, ..) => None,
    })
}

/// What's wrong with the case where one process builds it with the edit, and once more without, in `dir`, if something is. (What a process knows of a module
/// outlives a build.)
fn wrong_in_one_process(case: &Case, slean: &Path, dir: &Path) -> Result<Option<String>, String> {
    let modules: Vec<String> = (case.before.iter())
        .map(|(name, _)| name.trim_end_matches(".lean").to_string())
        .collect();
    let all = [
        ("", &case.before),
        ("edit", &case.after),
        ("back", &case.before),
    ];
    for (to, files) in all {
        let to = dir.join(to);
        std::fs::create_dir_all(&to).map_err(|e| at(&to, e))?;
        for (name, text) in files {
            let file = to.join(name);
            std::fs::write(&file, text).map_err(|e| at(&file, e))?;
        }
    }
    let package = Package {
        name: "case",
        lib: "Case",
        roots: &modules,
        requires: &[],
        cache: None,
        needs: None,
    };
    std::fs::write(dir.join("lakefile.lean"), lakefile_in_lean(&package))
        .map_err(|e| at(dir, e))?;
    let before = Build::run(slean, dir, "before", None)?;
    let back = Build::run_each(slean, dir, "twice", None, &["edit", "back"])?;
    let another = back.differs(&before, &modules, false);
    Ok(another.map(|how| {
        format!(
            "WRONG WHERE ONE PROCESS BUILDS TWICE: beside what it was, once the edit is taken back: {how}"
        )
    }))
}

/// What's wrong with the case where the modules between the first one that's edited and the last are a package's, in `dir`, if something is: their packs are one, as an
/// install leaves them, and the last one is built over that. What they import is in another package, whose modules the project builds.
fn wrong_over_a_pack(case: &Case, slean: &Path, dir: &Path) -> Result<Option<String>, String> {
    let is_edited = |file: &(String, String)| !case.after.contains(file);
    let last = case.before.len() - 1;
    let Some(first) = case.before[..last].iter().position(is_edited) else {
        return Ok(None);
    };
    if first + 1 == last {
        return Ok(None);
    }
    let of = |i: usize| match i {
        i if i <= first => "below",
        i if i < last => "between",
        _ => "",
    };
    let modules: Vec<String> = (case.before.iter())
        .map(|(name, _)| name.trim_end_matches(".lean").to_string())
        .collect();
    for (name, requires) in [
        ("below", vec![]),
        ("between", vec![("below", "../below".to_string())]),
        (
            "",
            ["below", "between"].map(|p| (p, p.to_string())).to_vec(),
        ),
    ] {
        let of_it = modules.iter().enumerate().filter(|(i, _)| of(*i) == name);
        let roots: Vec<String> = of_it.map(|(_, m)| m.clone()).collect();
        let package = Package {
            name: if name.is_empty() { "case" } else { name },
            lib: &format!("Case{name}"),
            roots: &roots,
            requires: &requires,
            cache: None,
            needs: None,
        };
        let to = dir.join(name);
        std::fs::create_dir_all(&to).map_err(|e| at(&to, e))?;
        std::fs::write(to.join("lakefile.toml"), package.lakefile()).map_err(|e| at(&to, e))?;
    }
    let build = |what: &str, files: &Files| {
        let place = |name: &String| modules.iter().position(|m| format!("{m}.lean") == *name);
        files.iter().try_for_each(|(name, text)| {
            let file = dir.join(of(place(name).unwrap_or(last))).join(name);
            std::fs::write(&file, text).map_err(|e| at(&file, e))
        })?;
        Build::run(slean, dir, what, None)
    };
    build("before", &case.before)?;
    crate::pack_package::gather(&dir.join("between/.lake/build"), "between")?;
    // (its record is of a run over that pack)
    let own = dir.join(".lake/build");
    std::fs::remove_dir_all(&own).map_err(|e| at(&own, e))?;
    build("over", &case.before)?;
    let mut after = build("after", &case.after)?;
    let all: Vec<PathBuf> = [dir.to_owned()].into_iter().chain(beside(dir)).collect();
    for package in &all {
        let lake = package.join(".lake");
        std::fs::rename(&lake, package.join("kept")).map_err(|e| at(&lake, e))?;
    }
    let mut new = build("new", &case.after)?;
    after.over_a_pack(&mut new, "between");
    let another = after.differs(&new, &modules, false);
    Ok(another
        .map(|how| format!("WRONG OVER A PACKAGE'S PACK: beside a build from nothing: {how}")))
}

/// What's wrong with the case, in `dir`, where each module that would stay is built all the same, to see if that's right ([`AGAIN`]), if something
/// is. After the edit nothing may be found. Then no record says any more that something was asked for, and the edit is taken back: every module above it would
/// stay, and it has to be found just where one comes out as another; and not where it says something else in each run (or goes by the count of heartbeats, which is another in each), which its record says no more then, either.
fn wrong_where_it_is_seen_to(
    case: &Case,
    slean: &Path,
    dir: &Path,
) -> Result<Option<String>, String> {
    let modules: Vec<String> = (case.before.iter())
        .map(|(name, _)| name.trim_end_matches(".lean").to_string())
        .collect();
    std::fs::create_dir_all(dir).map_err(|e| at(dir, e))?;
    let package = Package {
        name: "case",
        lib: "Case",
        roots: &modules,
        requires: &[],
        cache: None,
        needs: None,
    };
    std::fs::write(dir.join("lakefile.toml"), package.lakefile()).map_err(|e| at(dir, e))?;
    let write = |files: &Files| {
        files.iter().try_for_each(|(name, text)| {
            let file = dir.join(name);
            std::fs::write(&file, text).map_err(|e| at(&file, e))
        })
    };
    write(&case.before)?;
    Build::run(slean, dir, "before", None)?;
    write(&case.after)?;
    let after = Build::again(slean, dir, "after")?;
    const FOUND: &str = "as it was, and wrongly: built again";
    // (a run that was given the count of heartbeats goes by that: how many a run takes until then isn't the same each time)
    let counts = after.why.contains("the count of heartbeats");
    if after.said.contains(FOUND) {
        return Ok(Some(format!("WRONG, AS LAKE FOUND: {}", after.said)));
    }
    for m in &modules {
        let [own, trace] =
            ["slean", "trace"].map(|end| dir.join(format!(".lake/build/lib/lean/{m}.{end}")));
        if let Some((_, mut kept)) = lake_traces::kept_in(&own, &trace) {
            if let Some(asked) = &mut kept.asked {
                asked.record = slean_base::record::Record::default();
            }
            lake_traces::fill_new(&own, &[], &[], &kept).map_err(|e| at(&own, e))?;
        }
    }
    write(&case.before)?;
    let back = Build::again(slean, dir, "back")?;
    // (as it was after the edit, which is what would have stayed: its files, and what its run said)
    let is_another = |m: &&String| {
        let runs = format!("{m}.slean: would stay, and runs to see");
        let its = |of: &Build| {
            let its = |(f, says): (&String, &Vec<u8>)| {
                let end = f.split_once(&format!("lib/lean/{m}."))?.1;
                match end.ends_with(".trace") {
                    false => Some(says.clone()),
                    true => {
                        let trace: serde_json::Value = serde_json::from_slice(says).ok()?;
                        Some(format!("{} {}", trace["outputs"], trace["log"]).into_bytes())
                    }
                }
            };
            of.files.iter().filter_map(its).collect::<Vec<_>>()
        };
        back.why.contains(&runs) && its(&after) != its(&back)
    };
    let another = modules.iter().find(is_another);
    let found = back.said.contains(FOUND);
    let varies = |m: &String| back.why.contains(&format!("{m}.slean: varies by itself"));
    Ok(match another {
        Some(m) if counts && !found && varies(m) => None,
        _ if case.comes == Comes::Varies => match (found, another) {
            (true, _) => Some(format!("LAKE CALLS IT WRONG that it varies: {}", back.said)),
            (false, None) => Some(SAME.to_string()),
            (false, Some(_)) => None,
        },
        Some(m) if !found => Some(format!(
            "LAKE DOESN'T FIND that {m} is another: {}",
            back.said
        )),
        None if found => Some(format!(
            "LAKE FINDS ANOTHER ONE where there's none: {}",
            back.said
        )),
        _ => None,
    })
}

/// How many modules have the last one's text where they share an import ([`wrong_where_many_share`]).
const MANY: usize = 4;

/// What's wrong with the case where [`MANY`] modules have the last one's text, in `dir`, if something is; and how many of these took an import that another
/// one had made, in the first build. After the edit, that's held beside a build from nothing in which each imports by itself.
fn wrong_where_many_share(
    case: &Case,
    slean: &Path,
    dir: &Path,
) -> Result<(Option<String>, usize), String> {
    let last = case.before.len() - 1;
    let module = |name: &str| name.trim_end_matches(".lean").to_string();
    let many = |files: &Files| -> Files {
        let (_, text) = &files[last];
        let same = (0..MANY).map(|i| (format!("Same/S{i}.lean"), text.clone()));
        files[..last].iter().cloned().chain(same).collect()
    };
    let modules: Vec<String> = many(&case.before).iter().map(|f| module(&f.0)).collect();
    let roots: Vec<String> = modules.iter().map(|m| m.replace('/', ".")).collect();
    let package = Package {
        name: "case",
        lib: "Case",
        roots: &roots,
        requires: &[],
        cache: None,
        needs: None,
    };
    let same = dir.join("Same");
    std::fs::create_dir_all(&same).map_err(|e| at(&same, e))?;
    std::fs::write(dir.join("lakefile.toml"), package.lakefile()).map_err(|e| at(dir, e))?;
    let write = |files: &Files| {
        many(files).iter().try_for_each(|(name, text)| {
            let file = dir.join(name);
            std::fs::write(&file, text).map_err(|e| at(&file, e))
        })
    };
    let build = |what: &str, shares: bool| {
        let args = ["build", "--no-ansi"];
        let imports = dir.join(format!("{what}.imports"));
        let (lake, log) = (
            Build::lake(slean, dir, None, &args),
            dir.join(format!("{what}.log")),
        );
        let bases = match shares {
            true => "session-base-min-modules=1",
            false => "session-bases=0",
        };
        let lake = lake.env("SLEAN_TUNE", bases);
        let why = dir.join(format!("{what}.asked"));
        let logs = format!("asked={},env-loader={}", why.display(), imports.display());
        let its = Build::ran_as(&lake.env("SLEAN_LOG", logs), dir, &log, &why)?;
        let said = std::fs::read_to_string(&imports).unwrap_or_default();
        Ok::<_, String>((its, said.matches("base taken ").count()))
    };
    write(&case.before)?;
    let (_, taken) = build("before", true)?;
    write(&case.after)?;
    let (after, _) = build("after", true)?;
    let alone = |what: &str| {
        let _ = std::fs::remove_dir_all(dir.join(".lake"));
        Ok::<_, String>(build(what, false)?.0)
    };
    let new = alone("new")?;
    let Some(how) = after.differs(&new, &modules, true) else {
        return Ok((None, taken));
    };
    // (whatever a module says of the clock is another each time; and its count of heartbeats is another one where it's given its import)
    let varies = after.differs(&new, &modules, false).is_none()
        && (after.why.contains("the count of heartbeats")
            || alone("again")?.differs(&new, &modules, true).is_some());
    let how = format!("WRONG WHERE MODULES SHARE AN IMPORT: beside a build from nothing: {how}");
    Ok(((!varies).then_some(how), taken))
}

/// Builds the project of `tests/skip/together` in `dir` with the toolchain at `slean`, and compares its records with
/// those of each module alone. An error if no module was given an import that another one had made, or the beginning of
/// its own.
fn together(root: &Path, slean: &Path, dir: PathBuf, jobs: usize) -> Result<(), String> {
    let from = root.join("tests/skip/together");
    let mut files = Vec::new();
    crate::util::walk(&from, &mut files);
    for f in &files {
        let to = dir.join(f.strip_prefix(&from).unwrap_or(f));
        std::fs::create_dir_all(to.parent().unwrap_or(&dir)).map_err(|e| at(&to, e))?;
        std::fs::copy(f, &to).map_err(|e| at(f, e))?;
    }
    let imports = dir.join("imports.log");
    let build = clean_env(Spec::new(slean.join("bin/lake"), &dir))
        .env("SLEAN_CDN", "0")
        .env("CI", "1")
        .env("SLEAN_LOG", format!("env-loader={}", imports.display()))
        .args(["build", "--no-cache"]);
    let log = dir.join("build.log");
    let ran = process::run(&build, &log)?;
    if !matches!(ran.exit, Exit::Code(0)) {
        return Err(at(&log, ran.exit));
    }
    let said = std::fs::read_to_string(&imports).map_err(|e| at(&imports, e))?;
    for how in ["\nbase taken ", "\nextend "] {
        if !said.contains(how) {
            return Err(at(&imports, format!("no line has `{}`", how.trim())));
        }
    }
    crate::skip_replay::as_when_alone(&dir, slean, dir.join("out"), jobs)
}

pub fn run_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let known = ["toolchain", "stock", "filter", "jobs", "blind"];
    let args = Args::parse(args, &known[..4])?;
    args.check(&known)?;
    let root = repo_root();
    let dir = |name: &str| {
        let given = args.value(name);
        given
            .map(|v| std::path::absolute(v).map_err(|e| format!("{v}: {e}")))
            .transpose()
    };
    let slean = dir("toolchain")?.unwrap_or_else(|| root.join("target/slean-toolchain"));
    let stock = std::path::absolute(crate::util::stock_dir(args.value("stock"))?)
        .map_err(|e| format!("--stock: {e}"))?;
    let mut files = Vec::new();
    crate::util::walk(&root.join("tests/skip"), &mut files);
    files.retain(|f| f.extension().is_some_and(|e| e == "cases"));
    files.sort();
    let mut cases = Vec::new();
    let filter = args.value("filter").unwrap_or_default();
    for f in &files {
        let text = std::fs::read_to_string(f).map_err(|e| at(f, e))?;
        let mut its = parse(&text).map_err(|e| at(f, e))?;
        if !f.ends_with(filter) {
            its.retain(|c| c.title.contains(filter));
        }
        cases.extend(its);
    }
    if cases.is_empty() {
        return Err("no case".to_string());
    }
    let jobs = crate::util::jobs(&args, 1 << 29);
    let library = names_under(&[slean.join("lib/lean")], jobs)?;
    let library: FxHashSet<u64> = library.into_iter().flatten().collect();
    let out = root.join("target/skip-cases");
    let _ = std::fs::remove_dir_all(&out);
    let all: Vec<(usize, &Case)> = cases.iter().enumerate().collect();
    // (what's held beside a build from nothing says the same in each run)
    let is_fixed = |case: &Case| !args.has("blind") && case.comes != Comes::Varies;
    let side = |i: usize, lean: &Path, is_slean: bool| Side {
        lean: lean.join("bin/lean"),
        dir: out.join(format!("{i}/{}", if is_slean { "slean" } else { "stock" })),
        is_slean,
    };
    let found = par_map(&all, jobs, |(i, case)| {
        let sides = [side(*i, &stock, false), side(*i, &slean, true)];
        wrong(case, sides, &library, args.has("blind")).unwrap_or_else(Some)
    });
    let in_lake = |cache: bool| {
        par_map(&all, jobs, |(i, case)| {
            let (dir, cache) = match cache {
                false => ("lake", None),
                true => ("cached", Some(i % 2 == 0)),
            };
            let dir = out.join(format!("{i}/{dir}"));
            let wrong = || wrong_in_lake(case, &slean, &dir, cache).unwrap_or_else(Some);
            (!args.has("blind")).then(wrong).flatten()
        })
    };
    let (in_lake, with_cache) = (in_lake(false), in_lake(true));
    let in_one = par_map(&all, jobs, |(i, case)| {
        let dir = out.join(format!("{i}/one-process"));
        let wrong = || wrong_in_one_process(case, &slean, &dir).unwrap_or_else(Some);
        is_fixed(case).then(wrong).flatten()
    });
    let over = par_map(&all, jobs, |(i, case)| {
        let dir = out.join(format!("{i}/over-a-pack"));
        let wrong = || wrong_over_a_pack(case, &slean, &dir).unwrap_or_else(Some);
        is_fixed(case).then(wrong).flatten()
    });
    let seen_to = par_map(&all, jobs, |(i, case)| {
        let dir = out.join(format!("{i}/seen-to"));
        let once = || {
            let _ = std::fs::remove_dir_all(&dir);
            wrong_where_it_is_seen_to(case, &slean, &dir).unwrap_or_else(Some)
        };
        // (by a project from nothing each time: once a module was seen to vary, its record says so, and it's never compared again)
        let wrong = || {
            (0..TRIES)
                .map(|_| once())
                .find(|how| how.as_deref() != Some(SAME))
        };
        let wrong = || wrong().unwrap_or_else(|| Some(SAME.to_string()));
        (!args.has("blind")).then(wrong).flatten()
    });
    let sharing = par_map(&all, jobs, |(i, case)| {
        let dir = out.join(format!("{i}/sharing"));
        let its = || wrong_where_many_share(case, &slean, &dir).unwrap_or_else(|e| (Some(e), 0));
        is_fixed(case).then(its).unwrap_or_default()
    });
    let (sharing, taken): (Vec<_>, Vec<usize>) = sharing.into_iter().unzip();
    let mut bad = Vec::new();
    let each = [found, in_lake, with_cache, in_one, over, seen_to, sharing];
    for ((i, case), wrong) in each.into_iter().flat_map(|of| all.iter().zip(of)) {
        bad.extend(wrong.map(|w| format!("{} (target/skip-cases/{i}): {w}", case.title)));
    }
    let of = |comes| cases.iter().filter(|c| c.comes == comes).count();
    let [kept, runs, neednt, varies] =
        [Comes::Kept, Comes::Runs, Comes::Neednt, Comes::Varies].map(of);
    println!(
        "skip-cases: {} cases: {kept} kept, {runs} have to run again, {neednt} do and needn't, {varies} vary by themselves and are kept; {} times a module took another one's import",
        cases.len(),
        taken.iter().sum::<usize>()
    );
    if filter.is_empty() && !args.has("blind") {
        let of = |e| bad.push(format!("the modules of one build: {e}"));
        together(&root, &slean, out.join("together"), jobs).unwrap_or_else(of);
    }
    match bad.is_empty() {
        true => Ok(()),
        false => Err(format!(
            "skip-cases: {} wrong:\n{}",
            bad.len(),
            bad.join("\n")
        )),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 043 FR34: what a stopped build left in the making is told from what a module left, and a build is compared without it.
    #[test]
    fn what_a_stopped_build_left_in_the_making_is_known() {
        let dir = std::env::temp_dir().join(format!("xtask-in-the-making-{}", std::process::id()));
        let of = |files: &[&str]| {
            let lib = dir.join(".lake/build/lib/lean/P");
            let _ = std::fs::remove_dir_all(&dir);
            std::fs::create_dir_all(&lib).unwrap();
            for file in files {
                std::fs::write(lib.join(file), "").unwrap();
            }
            Build {
                built: true,
                said: String::new(),
                why: String::new(),
                files: crate::incr_lake::outputs(&dir).unwrap(),
            }
        };
        let new = of(&["M.slean"]);
        for made in ["M.slean.1191094db1ac6342.part", "M.slean.last"] {
            let its = of(&["M.slean", made]);
            let left = in_the_making(&dir).unwrap();
            assert_eq!(left, BTreeSet::from([format!("lib/lean/P/{made}")]));
            assert!(its.differs(&new, &[], true).is_some());
            assert_eq!(its.without(&left).differs(&new, &[], true), None);
        }
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// spec 043 FR34: a file's cases, each with its modules and its edit.
    #[test]
    fn a_file_s_cases() {
        let text = "What it's about.\n--! case one\n--! runs\n--! file A.lean\ndef a := 1\n--! file B.lean\nimport A\n--! then\n--! more A.lean\ndef b := 2\n\
                    --! case two\n--! file A.lean\nx\n--! file C.lean\ny\n--! file B.lean\nz\n--! then\n--! more 2 A.lean\nt#\n--! file C.lean\nw\n";
        let all = parse(text).unwrap();
        let of = |files: &Files| -> Vec<String> {
            files.iter().map(|(n, t)| format!("{n} {t}")).collect()
        };
        assert_eq!((all[0].title.as_str(), all[0].comes), ("one", Comes::Runs));
        assert_eq!(
            of(&all[0].before),
            ["A.lean def a := 1\n", "B.lean import A\n"]
        );
        assert_eq!(
            of(&all[0].after),
            ["A.lean def a := 1\ndef b := 2\n", "B.lean import A\n"]
        );
        assert_eq!((all.len(), all[1].comes), (2, Comes::Kept));
        assert_eq!(
            of(&all[1].after),
            ["A.lean x\nt0\nt1\n", "C.lean w\n", "B.lean z\n"]
        );
        for wrong in [
            "--! kept\n",
            "--! case a\n--! file A.lean\n--! file B.lean\n",
            "--! case a\n--! file A.lean\n--! file B.lean\n--! then\n--! more B.lean\nx\n",
            "--! case a\n--! file A.lean\n--! file B.lean\n--! then\n--! more C.lean\nx\n",
            "--! case a\n--! files A.lean\n",
        ] {
            assert!(parse(wrong).is_err(), "{wrong}");
        }
    }
}
