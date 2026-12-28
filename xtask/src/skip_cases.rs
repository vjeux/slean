//! spec 043 FR34: `cargo xtask skip-cases`: small edits that add something to a module, and whether the one above it is
//! kept.
//!
//! Each file `tests/skip/*.cases` has many: a description, then markers at the start of a line:
//!
//! - `--! case TITLE`: a case begins;
//! - `--! kept`, `--! runs` or `--! needn't`: what comes of its last module after the edit. It's kept; it runs again, and stock Lean makes another
//!   one then; or it runs again though stock Lean makes the same, which costs time and nothing else;
//! - `--! file M.lean`: the lines up to the next marker are the text of the module `M`. The modules come in the order of their imports, and the last
//!   one loads them all;
//! - `--! then`: the edit begins. `--! more M.lean`: the lines stand at the end of `M` besides; `--! more N M.lean`: they stand there `N` times, each
//!   `#` replaced by 0 to `N` − 1; `--! file M.lean`: `M`'s new text.
//!
//! slean and stock Lean each build the modules, and once more after the edit. The last module's record of its first run
//! says whether `lake build` would have run it again ([`slean_pack::changes::why_again`]). It has to be what the case
//! says; and one that's kept has to come out as it was, its files and what it says, by stock Lean and by slean.
//!
//! The runs of a `lake build` share a process, and an import that one of them made goes to the others. So the project
//! `tests/skip/together` is built, whose modules have a few imports among them, and each module's record from there has
//! to have all that the module asks in a process of its own.

use crate::skip_replay::{at, compare, names_in, names_under};
use crate::util::{Args, par_map, repo_root};
use slean_base::hash::table::FxHashSet;
use slean_base::in_vain::Record;
use slean_base::names::{self, Name};
use slean_oracle::process::{self, Exit, Spec};
use slean_oracle::toolchain::clean_env;
use slean_pack::changes::{self, Changed};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

pub const USAGE: &str = "  skip-cases [--toolchain DIR] [--stock DIR] [--filter TEXT] [--jobs N] [--blind]
      Whether a module above an edit that adds something is kept where it's right, and only there (spec 043 FR34):
      the cases of tests/skip, by slean's toolchain (default target/slean-toolchain) and by stock Lean's (default
      LEAN_SYSROOT). --filter: those whose titles have TEXT. --blind: judges by empty records, so that it has to find
      modules kept wrongly.
";

/// What comes of the last module.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Comes {
    Kept,
    Runs,
    Neednt,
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
        Ok(bytes) => Record::from_bytes(&bytes).ok_or_else(|| at(&asked, "no record"))?,
        Err(_) => return Ok(Some("it didn't build".to_string())),
    };
    let first = |name: &str| slean.dir.join(name).with_extension("first");
    let below = &case.after[..case.after.len() - 1];
    for (name, _) in below {
        let pack = slean.dir.join(name).with_extension("slean");
        std::fs::copy(&pack, first(name)).map_err(|e| at(&pack, e))?;
    }
    slean.write(&case.after)?;
    let mut changed: Vec<(u64, Changed)> = Vec::new();
    // which module has which names, before or now
    let mut has: Vec<FxHashSet<u64>> = Vec::new();
    for (name, _) in below {
        let ran = slean.run(name)?;
        if !ran.built {
            return Err(format!("slean doesn't take the edit: {name}: {}", ran.said));
        }
        let (old, new) = (first(name), slean.dir.join(name).with_extension("slean"));
        let its = [names_in(&old)?, names_in(&new)?];
        has.push(its.into_iter().flatten().flatten().collect());
        let module: Name = names::printed(name.trim_end_matches(".lean")).collect();
        changed.push((module.lean_hash(), compare(&old, &new)?));
    }
    let elsewhere = |name: u64, i: usize| {
        let others = has.iter().enumerate().filter(|(k, _)| *k != i);
        library.contains(&name) || others.into_iter().any(|(_, names)| names.contains(&name))
    };
    // (one that's as it was adds nothing, and its names count as another module's)
    let below = changed.iter().map(|(module, how)| (*module, how));
    let given = slean.a_lean();
    let moved = || record.moved(&slean.dir, &|name| given.variable(name));
    Ok(changes::why_again(&record, below, elsewhere).or_else(moved))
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
        came.push(differs(&before.ok_or("no module")?, &side.run(last)?));
    }
    let [stock, slean] = &came[..] else {
        return Err("two Leans".to_string());
    };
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
        .env("SLEAN_DEBUG", "asked")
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
    for f in &files {
        let text = std::fs::read_to_string(f).map_err(|e| at(f, e))?;
        cases.extend(parse(&text).map_err(|e| at(f, e))?);
    }
    let filter = args.value("filter").unwrap_or_default();
    cases.retain(|c| c.title.contains(filter));
    if cases.is_empty() {
        return Err("no case".to_string());
    }
    let jobs = crate::util::jobs(&args, 2 << 30);
    let library = names_under(&[slean.join("lib/lean")], jobs)?;
    let library: FxHashSet<u64> = library.into_iter().flatten().collect();
    let out = root.join("target/skip-cases");
    let _ = std::fs::remove_dir_all(&out);
    let all: Vec<(usize, &Case)> = cases.iter().enumerate().collect();
    let side = |i: usize, lean: &Path, is_slean: bool| Side {
        lean: lean.join("bin/lean"),
        dir: out.join(format!("{i}/{}", if is_slean { "slean" } else { "stock" })),
        is_slean,
    };
    let found = par_map(&all, jobs, |(i, case)| {
        let sides = [side(*i, &stock, false), side(*i, &slean, true)];
        wrong(case, sides, &library, args.has("blind")).unwrap_or_else(Some)
    });
    let mut bad = Vec::new();
    for ((i, case), wrong) in all.iter().zip(found) {
        bad.extend(wrong.map(|w| format!("{} (target/skip-cases/{i}): {w}", case.title)));
    }
    let of = |comes| cases.iter().filter(|c| c.comes == comes).count();
    let (kept, runs, neednt) = (of(Comes::Kept), of(Comes::Runs), of(Comes::Neednt));
    println!(
        "skip-cases: {} cases: {kept} kept, {runs} have to run again, {neednt} do and needn't",
        cases.len()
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
