//! `cargo xtask oracle depths` (spec 040 FR114): how deep Lean's recursion goes in each command of Lean's tests, on both
//! sides.
//!
//! Lean ends a command whose recursion gets deeper than `maxRecDepth`, and slean's engines take a level where Lean's functions
//! do. With a level too many a file that Lean accepts fails at the edge of the limit, and with a step that Lean doesn't take,
//! or takes elsewhere, it may fail far from it. No other corpus shows that before a file fails: half of the commands of Lean's
//! tests need 10 levels or fewer, and have 512.
//!
//! `data/depths.lean` elaborates a file command by command and says for each the smallest `maxRecDepth` that is enough. A
//! command that needs more in slean than in stock Lean fails the run, unless `data/depths.txt` has it and it needs no more
//! than that says. One that needs less is counted, and one whose number is another from run to run in stock Lean itself isn't
//! compared (`~` in the list).

use crate::corpora::lean_tests::{REV, URL};
use crate::fetch;
use crate::hash::KeyBuilder;
use crate::pool::{self, Job};
use crate::process::{self, Exit, Spec};
use crate::room::{AtOnce, MIB};
use crate::slean::Slean;
use crate::toolchain::{self, Reference};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::time::Duration;

const PROGRAM: &str = include_str!("../data/depths.lean");

/// The commands that may need more, and how much.
const LIST: &str = include_str!("../data/depths.txt");

/// What a file may take on a side, one that hangs: what it said until then counts. (The program itself ends a long one
/// after so many heartbeats.)
const TIME: Duration = Duration::from_secs(900);

/// The last line of a file whose other commands are left out.
const CUT: &str = "(the rest is left out)\n";

/// Each run of its last command imports all of Lean once more and keeps it.
const TOO_LARGE: &str = "importStructure.lean";

/// How many differences a failure shows.
const SHOWN: usize = 40;

pub struct Options {
    /// Only the files whose name holds this.
    pub filter: String,
    pub jobs: AtOnce,
    /// Stock Lean's side made again.
    pub rerun: bool,
}

/// How many files run at once: `asked`, or up to a hundred. (Measured: 41 hold 34 GiB together, 32 as much, one alone up to 3.)
pub fn at_once(asked: Option<usize>) -> AtOnce {
    AtOnce::of(asked, 1100 * MIB).at_most(100)
}

/// How deep the commands of a file go: its line and its kind, and the smallest limit that is enough, if there is one.
type Depths = Vec<(String, u32)>;

fn parse(text: &str) -> Depths {
    let command = |l: &str| {
        let (_, l) = l.split_once("depth of ")?;
        let (command, depth) = l.rsplit_once(": ")?;
        let depth: u32 = depth.parse().ok()?;
        Some((
            command.to_string(),
            if depth == 0 { u32::MAX } else { depth },
        ))
    };
    text.lines().filter_map(command).collect()
}

/// What the list says of a command.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Listed {
    /// The most that slean may need.
    Most(u32),
    /// It's not compared: what it needs depends on which of its tasks is done first, in stock Lean too.
    Varies,
}

/// The list: `<file>:<line> <stock Lean's> <the most in slean>`, the numbers, or `~<file>:<line>` for [`Listed::Varies`].
fn parse_list(text: &str) -> Result<BTreeMap<String, Listed>, String> {
    let lines = text.lines().map(str::trim);
    let lines = lines.filter(|l| !l.is_empty() && !l.starts_with('#'));
    let entry = |l: &str| {
        if let Some(at) = l.strip_prefix('~') {
            return (!at.contains(' ')).then(|| (at.to_string(), Listed::Varies));
        }
        let [at, stock, most] = l.split(' ').collect::<Vec<_>>()[..] else {
            return None;
        };
        let (stock, most) = (stock.parse::<u32>().ok()?, most.parse::<u32>().ok()?);
        (stock < most).then(|| (at.to_string(), Listed::Most(most)))
    };
    let entry = |l| entry(l).ok_or_else(|| format!("data/depths.txt: {l:?}"));
    lines.map(entry).collect()
}

/// What a run found.
#[derive(Default)]
struct Found {
    same: usize,
    less: usize,
    /// The commands that need more, with stock Lean's number and slean's.
    more: BTreeMap<String, (u32, u32)>,
    /// The files whose commands aren't the same ones, or that slean ended before stock Lean did.
    short: Vec<String>,
    /// The files with commands that are left out, as stock Lean takes too long for them.
    cut: usize,
}

impl Found {
    fn add(&mut self, file: &str, stock: &Depths, slean: &Depths) {
        let same = stock.iter().zip(slean).take_while(|(a, b)| a.0 == b.0);
        let mut compared = 0;
        for ((command, stock), (_, slean)) in same {
            compared += 1;
            let line = command.split(' ').next().unwrap_or_default();
            match slean.cmp(stock) {
                std::cmp::Ordering::Equal => self.same += 1,
                std::cmp::Ordering::Less => self.less += 1,
                std::cmp::Ordering::Greater => {
                    self.more.insert(format!("{file}:{line}"), (*stock, *slean));
                }
            }
        }
        if compared < stock.len() {
            self.short.push(file.to_string());
        }
    }

    /// What's wrong, given the `list`; with `whole`, a command of it that needs no more than in stock Lean is, too.
    fn wrong(&self, list: &BTreeMap<String, Listed>, whole: bool) -> Vec<String> {
        let deep = |n: u32| match n {
            u32::MAX => "more than 1000".to_string(),
            n => n.to_string(),
        };
        let is_listed = |at: &String, n: u32| match list.get(at) {
            Some(Listed::Most(most)) => n <= *most,
            Some(Listed::Varies) => true,
            None => false,
        };
        let more = self.more.iter().filter(|(at, (_, n))| !is_listed(at, *n));
        let more = more.map(|(at, (stock, slean))| {
            format!(
                "{at}: needs {}, in stock Lean {}",
                deep(*slean),
                deep(*stock)
            )
        });
        let short = self.short.iter();
        let short = short.map(|f| format!("{f}: slean doesn't come to all of its commands"));
        let gone = list.iter().filter(|(at, listed)| {
            whole && **listed != Listed::Varies && !self.more.contains_key(*at)
        });
        let gone = gone.map(|(at, _)| format!("{at}: needs no more, but is in data/depths.txt"));
        more.chain(short).chain(gone).collect()
    }
}

/// What the program says of `file`, run as `spec` does, with more `args`; and written to `to`, unless something else than
/// the program or a limit ended it.
///
/// Where stock Lean itself crashes, which is `is_stock`'s, what it said until then counts, as where its time is over (its 4.37.0 ends so
/// by `#eval (unsafe firstBorrowed xs, xs)` of interp_prims.lean, 11 times in 12). A crash of slean's is an error.
fn run(
    spec: Spec,
    program: &Path,
    file: &Path,
    args: &[&Path],
    to: &Path,
    is_stock: bool,
) -> Result<String, String> {
    let spec = spec.arg("--run").arg(program).arg(file).args(args);
    // (thousands of these run, some hundred at once)
    let spec = spec.env("LEAN_NUM_THREADS", "2").timeout(TIME);
    let part = to.with_extension("part");
    let ended = process::run_split(&spec, &part, &to.with_extension("err"))?.exit;
    let failed = |e| format!("{}: {e}", to.display());
    let mut said = String::from_utf8_lossy(&std::fs::read(&part).map_err(failed)?).into_owned();
    let crashed = matches!(ended, Exit::Signal(_));
    if crashed && !is_stock {
        return Err(format!("{}: {ended}", file.display()));
    }
    if crashed || ended.limit() {
        said += CUT;
    }
    std::fs::write(&part, &said).map_err(failed)?;
    std::fs::rename(&part, to).map_err(failed)?;
    Ok(said)
}

/// Compares how deep the commands of Lean's `tests/elab` go: a summary, or the commands that go deeper in slean. Stock
/// Lean's side is kept under `work` for the next run.
pub fn check(
    reference: &Reference,
    slean: &Slean,
    work: &Path,
    opts: &Options,
) -> Result<String, String> {
    let list = parse_list(LIST)?;
    let lean4 = work.join("src").join("lean4");
    fetch::git_checkout(URL, REV, &lean4, &work.join("logs"))?;
    let tests = lean4.join("tests").join("elab");
    let mut key = KeyBuilder::new("depths");
    let key = key.str(PROGRAM).str(&reference.githash).str(REV);
    let key = key.finish().hex();
    let dir = work.join("depths");
    let kept = dir.join(format!("stock-{}", &key[..16]));
    let ours = dir.join("slean");
    let made =
        |d: &PathBuf| std::fs::create_dir_all(d).map_err(|e| format!("{}: {e}", d.display()));
    [&kept, &ours].into_iter().try_for_each(made)?;
    let program = dir.join("depths.lean");
    std::fs::write(&program, PROGRAM).map_err(|e| format!("{}: {e}", program.display()))?;

    let entries = std::fs::read_dir(&tests).map_err(|e| format!("{}: {e}", tests.display()))?;
    let mut names: Vec<String> = (entries.flatten())
        .map(|e| e.file_name().to_string_lossy().into_owned())
        .filter(|n| n.ends_with(".lean") && n.contains(&opts.filter) && n != TOO_LARGE)
        .collect();
    names.sort();
    crate::run::some_are_asked("file of Lean's tests/elab", names.len(), &opts.filter)?;
    let size = |n: &String| tests.join(n).metadata().map_or(0, |m| m.len());
    let job = |item: String| Job {
        cost: size(&item) as f64,
        serial: false,
        long: false,
        item,
    };
    let both = |name: &String| -> Result<(String, String), String> {
        let (file, to) = (tests.join(name), kept.join(name).with_extension("txt"));
        let stock = match std::fs::read_to_string(&to) {
            Ok(said) if !opts.rerun => said,
            _ => run(
                reference.spec("lean", &tests),
                &program,
                &file,
                &[],
                &to,
                true,
            )?,
        };
        let spec = slean.apply(toolchain::clean_env(Spec::new(&slean.bin, &tests)));
        let said = ours.join(name).with_extension("txt");
        Ok((stock, run(spec, &program, &file, &[&to], &said, false)?))
    };
    let said = pool::run(
        "depths",
        names.iter().cloned().map(job).collect(),
        opts.jobs,
        both,
    );
    let mut found = Found::default();
    for (name, said) in names.iter().zip(said) {
        let (stock, slean) = said?;
        found.add(name, &parse(&stock), &parse(&slean));
        found.cut += usize::from(stock.ends_with(CUT));
    }

    let whole = opts.filter.is_empty();
    let compared = format!(
        "depths: {} commands of {} files need the same `maxRecDepth` as in {}, {} less, {} more; {} files aren't compared to their ends",
        found.same,
        names.len(),
        reference.name(),
        found.less,
        found.more.len(),
        found.cut,
    );
    if whole && found.same < 40_000 {
        return Err(format!("{compared}: too few"));
    }
    let wrong = found.wrong(&list, whole);
    if wrong.is_empty() {
        return Ok(format!("{compared}, as data/depths.txt says"));
    }
    let more = match wrong.len().saturating_sub(SHOWN) {
        0 => String::new(),
        n => format!("\n… and {n} more"),
    };
    let shown = wrong[..wrong.len().min(SHOWN)].join("\n");
    Err(format!("{compared}:\n{shown}{more}"))
}

#[cfg(test)]
mod tests {
    use super::*;

    const STOCK: &str = "depth of 1 a.def: 9\ndepth of 3 a.def: 17\nsays: 5\nand depth of 4 a.eval: 0\ndepth of 8 a.def: 20\n";

    fn wrong(slean: &str, list: &str, whole: bool) -> Vec<String> {
        let mut found = Found::default();
        found.add("f.lean", &parse(STOCK), &parse(slean));
        found.wrong(&parse_list(list).unwrap(), whole)
    }

    /// spec 040 FR114: the same numbers and smaller ones are right.
    #[test]
    fn a_command_that_needs_no_more_is_right() {
        assert!(wrong(STOCK, "", true).is_empty());
        let less = STOCK.replace(": 17", ": 2").replace(": 0", ": 70");
        assert!(wrong(&less, "", true).is_empty());
    }

    /// spec 040 FR114 (positive controls): a command that needs a level more fails the run, one that never has enough too,
    /// and so does a file whose commands aren't all there, or others.
    #[test]
    fn a_command_that_needs_more_is_wrong() {
        let of = |from: &str, to: &str| wrong(&STOCK.replace(from, to), "", false);
        let more = "f.lean:3: needs 18, in stock Lean 17";
        assert_eq!(of(": 17", ": 18"), [more]);
        let never = "f.lean:8: needs more than 1000, in stock Lean 20";
        assert_eq!(of(": 20", ": 0"), [never]);
        let short = "f.lean: slean doesn't come to all of its commands";
        assert_eq!(of("depth of 8 a.def: 20\n", ""), [short]);
        assert_eq!(of("3 a.def", "3 a.eval"), [short]);
    }

    /// spec 040 FR114: a listed command may need what the list says and no more; one that needs no more than in stock Lean
    /// fails a whole run.
    #[test]
    fn a_listed_command_may_need_what_the_list_says() {
        let list = "# why\nf.lean:3 17 19\n";
        let with = |n: u32| STOCK.replace(": 17", &format!(": {n}"));
        assert!(wrong(&with(18), list, true).is_empty() && wrong(&with(19), list, true).is_empty());
        assert_eq!(wrong(&with(20), list, true).len(), 1);
        assert_eq!(
            wrong(STOCK, list, true),
            ["f.lean:3: needs no more, but is in data/depths.txt"]
        );
        assert!(wrong(STOCK, list, false).is_empty());
        assert!(parse_list("f.lean:3 17 17\n").is_err() && parse_list("f.lean:3 17\n").is_err());
        assert!(!parse_list(LIST).unwrap().is_empty());
    }

    /// spec 040 FR114: where stock Lean crashes in a file, what it said until then is compared and the rest left out, as where its time is
    /// over; where slean does, the check fails (the positive control), and nothing is kept.
    #[cfg(unix)]
    #[test]
    fn stock_lean_s_own_crash_ends_a_file() {
        let dir = std::env::temp_dir().join(format!("slean-depths-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let (file, to) = (dir.join("a.lean"), dir.join("a.txt"));
        let says = |is_stock: bool, ends: &str| {
            let _ = std::fs::remove_file(&to);
            let script = format!("echo 'depth of 1 a.def: 9'; {ends}");
            let spec = Spec::new(Path::new("/bin/sh"), &dir).arg("-c").arg(script);
            run(spec, &file, &file, &[], &to, is_stock)
        };
        let crash = "kill -s SEGV $$";
        let said = says(true, crash).unwrap();
        assert_eq!(said, format!("depth of 1 a.def: 9\n{CUT}"));
        assert_eq!(std::fs::read_to_string(&to).unwrap(), said);
        assert_eq!(parse(&said).len(), 1);
        assert_eq!(says(true, "exit 1").unwrap(), "depth of 1 a.def: 9\n");
        assert!(says(false, crash).unwrap_err().contains("signal 11"));
        assert!(!to.exists());
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// spec 040 FR114: a command that varies in stock Lean is right whatever it needs, and isn't missed.
    #[test]
    fn a_command_that_varies_isnt_compared() {
        let list = "~f.lean:3\n";
        let more = STOCK.replace(": 17", ": 18");
        assert!(wrong(&more, list, true).is_empty() && wrong(STOCK, list, true).is_empty());
        let other = STOCK.replace(": 20", ": 21");
        assert_eq!(wrong(&other, list, true).len(), 1);
        assert!(parse_list("~f.lean:3 17 18\n").is_err());
    }
}
