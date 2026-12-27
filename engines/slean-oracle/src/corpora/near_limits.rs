//! spec 040 FR132: how much room slean leaves where stock Lean has some. All of Mathlib with a quarter of the usual limits of heartbeats, each
//! file by itself on both sides: whatever slean refuses there and stock Lean takes costs slean more than it costs stock Lean, by a factor
//! that nobody knows, and the next project that has such a step near its limit doesn't build. With the usual limits all of Mathlib builds, and
//! nothing says so. (Dec 27: at a quarter stock Lean refuses 67 of Mathlib's 8,713 files, slean 16 of these, and none alone.)
//!
//! `data/near-limits.txt` has the files that slean refuses there, too, a list for each version of Lean and its Mathlib, the same file on every
//! branch. One that isn't on it and that slean refuses got dearer, whatever stock Lean does with it: so a step back shows while everything still
//! builds. (Between 1.21.0 and 1.23.0 a project's 1,708 files refused at a quarter went from 36 to 75, and no check said it.) A run writes the file
//! that it would have wanted, so that a new line is a look at what differs.
//!
//! Slean is asked first, and stock Lean only where slean refuses: what it says of the others decides nothing, and it takes longer for all of them
//! than slean does. (For one file of Lean 4.33.1's Mathlib it runs for over half an hour with the low limits.)

use super::{Corpus, Options, Prepared};
use crate::corpus::{
    CmdTask, Ctx, Item, ItemResult, OutputMode, Program, Status, Step, Task, Tool,
};
use crate::fetch;
use crate::process::Exit;
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::time::Duration;

pub struct NearLimits;

/// The limits of stock Lean, in the units of its options, divided by this.
const OF: u64 = 4;
const LIMITS: [(&str, u64); 2] = [
    ("maxHeartbeats", 200_000),
    ("synthInstance.maxHeartbeats", 20_000),
];

/// What Mathlib's lakefile gives its files, but for the linters, which say nothing of a limit.
const MATHLIB: [&str; 3] = [
    "-Dpp.unicode.fun=true",
    "-DautoImplicit=false",
    "-DmaxSynthPendingDepth=3",
];

/// The files that slean refuses at these limits: under a line `== <version of Lean>` a module a line, behind `#` why.
const REFUSED: &str = include_str!("../../data/near-limits.txt");

/// This version's list, with what stands before it and behind it in the whole file.
fn own(all: &str) -> [&str; 3] {
    let version = slean_base::lean_release::ANSWERS_AS;
    let line = format!("\n== {version}\n");
    let at = all.find(&line);
    let from = at.unwrap_or_else(|| panic!("data/near-limits.txt has no list for {version}"));
    let from = from + line.len();
    let to = all[from - 1..]
        .find("\n== ")
        .map_or(all.len(), |i| from + i);
    [&all[..from], &all[from..to], &all[to..]]
}

/// The first word of a list's line, if it has one.
fn listed(list: &str) -> impl Iterator<Item = &str> {
    let entry = |line| str::split(line, '#').next()?.split_whitespace().next();
    list.lines().filter_map(entry)
}

/// Whether `lean` took the file (exit code 0) or refused it (1); `None` where it ended in another way: by a signal, a panic, without memory.
fn took(end: Exit) -> Option<bool> {
    match end {
        Exit::Code(0) => Some(true),
        Exit::Code(1) => Some(false),
        _ => None,
    }
}

/// What's said of a file that slean takes and that the list has, and of one that it refuses and that the list hasn't.
const TAKES_IT: &str = "slean takes it now: take it off data/near-limits.txt";
const DEARER: &str = "slean took it with a quarter of the limits, and doesn't any more (stock Lean doesn't either). Where that's meant, a line of \
                      data/near-limits.txt says why";

/// What an item comes to, and what's to say of it: `known` where slean refuses it and the list says so. `reference` is stock Lean's end, which is
/// asked for only where slean refuses the file.
fn judged(
    slean: Exit,
    known: bool,
    reference: impl FnOnce() -> Result<Exit, String>,
) -> Result<(Status, Option<&'static str>), String> {
    let wrong = |why| (Status::Fail, Some(why));
    Ok(match (took(slean), known) {
        (None, _) => wrong("slean's `lean` neither takes the file nor refuses it"),
        (Some(true), true) => wrong(TAKES_IT),
        (Some(true), false) => (Status::Pass, None),
        (Some(false), known) => match took(reference()?) {
            Some(false) if known => (Status::Pass, None),
            Some(false) => wrong(DEARER),
            Some(true) => {
                wrong("slean refuses it with a quarter of the limits, and stock Lean doesn't")
            }
            None => wrong(
                "slean refuses it with a quarter of the limits, and stock Lean neither takes the file nor refuses it",
            ),
        },
    })
}

/// [`judged`] for the module `id` of this version's list.
pub(crate) fn judge(
    id: &str,
    slean: Exit,
    reference: impl FnOnce() -> Result<Exit, String>,
) -> Result<(Status, Option<&'static str>), String> {
    judged(slean, listed(own(REFUSED)[1]).any(|m| m == id), reference)
}

/// The list with which `results` would be right but for what slean alone refuses: `list` without what slean takes now, and with what got dearer.
fn wanted(list: &str, results: &[ItemResult]) -> String {
    let said = |why: &str| {
        let of = results.iter().filter(move |r| r.detail.starts_with(why));
        of.map(|r| r.id.as_str()).collect::<BTreeSet<_>>()
    };
    let gone = said(TAKES_IT);
    let module = |line: &str| {
        line.split('#')
            .next()
            .unwrap_or_default()
            .trim()
            .to_string()
    };
    let (about, entries): (Vec<&str>, Vec<&str>) = list.lines().partition(|l| module(l).is_empty());
    let stay = entries
        .into_iter()
        .filter(|l| !gone.contains(module(l).as_str()));
    let mut lines: Vec<&str> = stay.chain(said(DEARER)).collect();
    lines.sort_by_key(|l| module(l));
    let mut out = about
        .into_iter()
        .chain(lines)
        .collect::<Vec<_>>()
        .join("\n");
    out.push('\n');
    out
}

/// Writes `data/near-limits.txt` into `reports` as `results`, of this corpus, would have wanted it, where that's another one, and says so.
pub(crate) fn write_wanted(
    reports: &Path,
    results: &[ItemResult],
) -> Result<Option<String>, String> {
    let [before, list, behind] = own(REFUSED);
    let wanted = wanted(list, results);
    if wanted == list {
        return Ok(None);
    }
    let to = reports.join("near-limits.txt");
    std::fs::create_dir_all(reports).map_err(|e| format!("{}: {e}", reports.display()))?;
    std::fs::write(&to, [before, &wanted, behind].concat())
        .map_err(|e| format!("{}: {e}", to.display()))?;
    Ok(Some(format!(
        "data/near-limits.txt as this run would have it: {}",
        to.display()
    )))
}

/// The arguments for `file`. An option of the command line gives way to one that the file sets, so a file that has raised a limit for itself keeps it.
fn args(file: &Path) -> Vec<String> {
    let limits = LIMITS.map(|(name, usual)| format!("-D{name}={}", usual / OF));
    MATHLIB
        .into_iter()
        .map(str::to_string)
        .chain(limits)
        .chain([file.to_string_lossy().into_owned()])
        .collect()
}

impl Corpus for NearLimits {
    fn name(&self) -> &'static str {
        "near-limits"
    }

    fn description(&self) -> &'static str {
        "all of Mathlib with a quarter of the limits of heartbeats: what slean refuses there and stock Lean takes"
    }

    fn prepare(&self, ctx: &Ctx, opts: &Options) -> Result<Prepared, String> {
        let (dir, lean_path) = super::mathlib::prepare_mathlib(ctx)?;
        let mut files: Vec<PathBuf> = vec![];
        fetch::files_under(&dir, Path::new("Mathlib"), &[], &mut files)?;
        files.retain(|f| f.extension().is_some_and(|e| e == "lean"));
        files.sort();
        let of = |f: &PathBuf| {
            let module = f.with_extension("").to_string_lossy().replace('/', ".");
            let size = std::fs::metadata(dir.join(f)).map_or(0, |m| m.len());
            Item {
                id: module,
                task: Task::Cmd(CmdTask {
                    dir: dir.clone(),
                    copy: false,
                    lean_path: lean_path.clone(),
                    setup: vec![],
                    step: Step {
                        program: Program::Tool(Tool::Lean),
                        args: args(f),
                    },
                    expect: vec![],
                    output: OutputMode::Room,
                    inputs: vec![dir.join(f)],
                    timeout: Duration::from_secs(1800),
                }),
                cost: size as f64 / 4000.0,
                serial: false,
            }
        };
        let items = files.iter().map(of).filter(|i| opts.selects(&i.id));
        Ok(Prepared {
            items: items.collect(),
            script_tree: None,
            notes: vec![],
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 040 FR132: a file gets a quarter of each limit, behind what Mathlib's lakefile gives it.
    #[test]
    fn a_file_gets_a_quarter_of_each_limit() {
        let args = args(Path::new("Mathlib/Order/Basic.lean"));
        assert!(args.contains(&"-DmaxHeartbeats=50000".to_string()));
        assert!(args.contains(&"-DsynthInstance.maxHeartbeats=5000".to_string()));
        assert_eq!(args.last().unwrap(), "Mathlib/Order/Basic.lean");
    }

    /// spec 040 FR132: what slean refuses and stock Lean takes is wrong, and so is what slean took before; a list that names a file which slean
    /// takes is wrong, too.
    #[test]
    fn a_file_that_got_dearer_is_wrong_whatever_stock_lean_does() {
        let of = |reference, slean, known| {
            let ends = || Ok(Exit::Code(reference));
            judged(Exit::Code(slean), known, ends).unwrap().0
        };
        assert_eq!(of(0, 0, false), Status::Pass);
        assert_eq!(of(1, 0, false), Status::Pass);
        assert_eq!(of(1, 1, true), Status::Pass);
        for wrong in [
            (0, 1, false),
            (0, 1, true),
            (1, 1, false),
            (0, 0, true),
            (1, 0, true),
        ] {
            assert_eq!(of(wrong.0, wrong.1, wrong.2), Status::Fail, "{wrong:?}");
        }
        // An end that is neither (a panic, no memory, a signal) is no refusal, on either side, and it's said of whom it is one.
        assert_eq!(of(134, 1, true), Status::Fail);
        let stopped = judged(Exit::Code(1), true, || Ok(Exit::Memory)).unwrap();
        assert!(stopped.1.is_some_and(|w| w.contains("stock Lean neither")));
        assert_eq!(of(134, 0, false), Status::Pass);
        let unasked = || panic!("stock Lean decides nothing here");
        for known in [false, true] {
            assert_eq!(of(1, 134, known), Status::Fail);
            let killed = judged(Exit::Signal(11), known, unasked).unwrap();
            assert_eq!(killed.0, Status::Fail);
            assert!(judged(Exit::Code(0), known, unasked).is_ok());
        }
        let list = "# why\nMathlib.A  # so\n\nMathlib.B\n";
        assert_eq!(listed(list).collect::<Vec<_>>(), ["Mathlib.A", "Mathlib.B"]);
        // Each version's list is found by itself, the last one too, and holds modules alone, in their order.
        let [before, list, behind] = own(REFUSED);
        assert_eq!([before, list, behind].concat(), REFUSED);
        assert!(before.starts_with("# ") && listed(list).count() > 5);
        let lists: Vec<&str> = REFUSED.split("\n== ").skip(1).collect();
        assert!(lists.len() >= 5);
        for of in lists {
            let (_, list) = of.split_once('\n').unwrap();
            let list: Vec<&str> = listed(list).collect();
            assert!(list.iter().all(|m| m.starts_with("Mathlib.")), "{list:?}");
            assert!(list.is_sorted_by(|a, b| a < b), "{list:?}");
        }
    }

    /// spec 040 FR132: a run says which list it would have wanted: what slean takes goes, what got dearer comes, each at its place and with what was
    /// written behind it, and what slean alone refuses isn't among them.
    #[test]
    fn a_run_writes_the_list_that_it_wanted() {
        let of = |id: &str, slean: i32, reference: i32, known: bool| {
            let ends = || Ok(Exit::Code(reference));
            let (status, why) = judged(Exit::Code(slean), known, ends).unwrap();
            ItemResult {
                status,
                detail: why
                    .map_or_else(String::new, |w| format!("{w}:\nMathlib/B.lean:1:0: error")),
                ..ItemResult::new(id, crate::corpus::Mode::Elab)
            }
        };
        let list = "# what it is\nMathlib.A  # so\nMathlib.C\nMathlib.D\n";
        let results = [
            of("Mathlib.A", 1, 1, true),
            of("Mathlib.B", 1, 1, false),
            of("Mathlib.C", 0, 0, true),
            of("Mathlib.E", 1, 0, false),
            of("Mathlib.F", 0, 1, false),
        ];
        assert_eq!(
            wanted(list, &results),
            "# what it is\nMathlib.A  # so\nMathlib.B\nMathlib.D\n"
        );
        assert_eq!(wanted(list, &results[..1]), list);
    }
}
