//! spec 040 FR132: how much room slean leaves where stock Lean has some. All of Mathlib with a quarter of the usual limits of heartbeats, each
//! file by itself on both sides: whatever slean refuses there and stock Lean takes costs slean more than it costs stock Lean, by a factor
//! that nobody knows, and the next project that has such a step near its limit doesn't build. With the usual limits all of Mathlib builds, and
//! nothing says so. (Dec 27: at a quarter stock Lean refuses 67 of Mathlib's 8,713 files, slean 16 of these, and none alone.)
//!
//! `data/near-limits.txt` has the files that slean refuses there, too, for this version's Mathlib. One that isn't on it and that slean refuses got
//! dearer, whatever stock Lean does with it: so a step back shows while everything still builds. (Between 1.21.0 and 1.23.0 a project's 1,708 files
//! refused at a quarter went from 36 to 75, and no check said it.)

use super::{Corpus, Options, Prepared};
use crate::corpus::{CmdTask, Ctx, Item, OutputMode, Program, Status, Step, Task, Tool};
use crate::fetch;
use crate::process::Exit;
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

/// The files that slean refuses at these limits: a module a line, behind `#` why.
const REFUSED: &str = include_str!("../../data/near-limits.txt");

/// The first word of a list's line, if it has one.
fn listed(list: &'static str) -> impl Iterator<Item = &'static str> {
    let entry = |line: &'static str| line.split('#').next()?.split_whitespace().next();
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

/// What an item's two ends come to, and what's to say of it: `known` where slean refuses it and the list says so.
fn judged(reference: Exit, slean: Exit, known: bool) -> (Status, Option<&'static str>) {
    let wrong = |why| (Status::Fail, Some(why));
    match (took(reference), took(slean), known) {
        (_, None, _) => wrong("slean's `lean` neither takes the file nor refuses it"),
        (_, Some(true), true) => wrong("slean takes it now: take it off data/near-limits.txt"),
        (_, Some(true), false) | (Some(false), Some(false), true) => (Status::Pass, None),
        (Some(false), Some(false), false) => wrong(
            "slean took it with a quarter of the limits, and doesn't any more (stock Lean doesn't either). Where that's meant, a line of \
             data/near-limits.txt says why",
        ),
        (Some(true) | None, Some(false), _) => {
            wrong("slean refuses it with a quarter of the limits, and stock Lean doesn't")
        }
    }
}

/// [`judged`] for the module `id` of this version's list.
pub(crate) fn judge(id: &str, reference: Exit, slean: Exit) -> (Status, Option<&'static str>) {
    judged(reference, slean, listed(REFUSED).any(|m| m == id))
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
        let of =
            |reference, slean, known| judged(Exit::Code(reference), Exit::Code(slean), known).0;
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
        // An end that is neither (a panic, no memory, a signal) is no refusal, on either side.
        assert_eq!(of(134, 1, true), Status::Fail);
        assert_eq!(of(134, 0, false), Status::Pass);
        for known in [false, true] {
            assert_eq!(of(1, 134, known), Status::Fail);
            let killed = judged(Exit::Code(1), Exit::Signal(11), known);
            assert_eq!(killed.0, Status::Fail);
        }
        let list = "# why\nMathlib.A  # so\n\nMathlib.B\n";
        assert_eq!(listed(list).collect::<Vec<_>>(), ["Mathlib.A", "Mathlib.B"]);
        assert!(listed(REFUSED).all(|m| m.starts_with("Mathlib.")));
    }
}
