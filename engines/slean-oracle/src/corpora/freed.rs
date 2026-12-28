//! `freed` (spec 003 FR17): a program that imports a file's modules, elaborates it, frees that environment, and elaborates the file once more. The files are
//! Lean's own tests, so that whatever slean keeps for a file past the call that made it comes up somewhere. On slean's side a freed region can't be read any
//! more (`SLEAN_DEBUG=freed-gone`): what still goes there ends `lean` by a signal, at once and each time, where a program that empties the file, or writes
//! over it, ends it now and then.
//!
//! (Dec 27, 2026: with 243 of these files slean ended by a signal on 38, in a dozen places of its own, which nobody had found by reading. Stock Lean, which
//! unmaps the region, did so on 25: six references of its own library point there. The program empties these first.)

use super::{Corpus, Options, Prepared};
use crate::corpus::{CmdTask, Ctx, Item, OutputMode, Program, Status, Step, Task, Tool};
use crate::process::Exit;
use slean_base::random::Random;
use std::path::PathBuf;
use std::time::Duration;

/// Its library, too, is read as files, and never from slean's pack, whose rows are no region of a file: stock Lean's.
const DRIVER: &str = include_str!("../../data/freed.lean");

/// How many files a run takes (`--full`: all), and the seed when none is given (`--seed`; each full check gives a new one, spec 004 FR82).
const SOME: usize = 240;
const SEED: u64 = 0x5eed_f4ee_0000_2026;

/// What `lean` runs these with on slean's side.
pub(crate) const ENV: &[(&str, &str)] = &[("SLEAN_DEBUG", "freed-gone"), ("LEAN_NUM_THREADS", "8")];

/// The files that can't be asked, each with why: what they say is another thing each time, or they leave something behind that runs after the
/// free, with stock Lean, too.
const NOT_ASKED: [(&str, &str); 11] = [
    ("646", "says how long it took"),
    ("no_grind_constProp", "says how long it took"),
    ("ioRandomBytes", "says random numbers"),
    ("ptrAddr", "says where an object lies"),
    ("file_not_found", "makes files that it looks for"),
    (
        "asyncThmExportedInfo",
        "waits for a promise that was kept already",
    ),
    ("async_base_functions", "its tasks run on"),
    ("async_dns", "its tasks run on"),
    ("async_http_idle_timeout", "its tasks run on"),
    ("context_async_race_cancels_losers", "its tasks run on"),
    ("withSetOptionIn", "its linter runs on"),
];

pub struct Freed;

/// `n` of `files`, those that `seed` picks, in their order.
fn some_of(mut files: Vec<PathBuf>, n: usize, seed: u64) -> Vec<PathBuf> {
    let mut rng = Random::new(seed);
    while files.len() > n {
        files.remove(rng.below(files.len()));
    }
    files
}

/// What a file's run comes to with slean, and what's to say of it where it's wrong.
pub(crate) fn judge(slean: Exit, output: &str) -> (Status, Option<&'static str>) {
    let why = match slean {
        Exit::Code(0) if output.trim_end().ends_with("the same") => return (Status::Pass, None),
        Exit::Code(0) => "after the free the file says something else than before it",
        Exit::Signal(_) => "slean read what the program had freed",
        _ => "the program that frees an environment didn't come to its end",
    };
    (Status::Fail, Some(why))
}

impl Corpus for Freed {
    fn name(&self) -> &'static str {
        "freed"
    }

    fn description(&self) -> &'static str {
        "Lean's tests in an environment that's then freed, and once more: whether slean still reads what's gone (spec 003 FR17)"
    }

    fn prepare(&self, ctx: &Ctx, opts: &Options) -> Result<Prepared, String> {
        let dir = super::lean_tests::checkout(ctx)?.join("tests/elab");
        let driver = ctx.work.join("freed.lean");
        crate::cache::write_atomic(&driver, DRIVER.as_bytes())?;
        let library = ctx.reference.dir.join("lib/lean");
        let entries = std::fs::read_dir(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        let mut files: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
        let is =
            |f: &PathBuf, name: &str| f.file_name().is_some_and(|n| *n == *format!("{name}.lean"));
        if let Some((name, _)) = NOT_ASKED
            .iter()
            .find(|(name, _)| !files.iter().any(|f| is(f, name)))
        {
            return Err(format!(
                "{}: no {name}.lean: take it off the list in freed.rs",
                dir.display()
            ));
        }
        files.retain(|f| f.extension().is_some_and(|e| e == "lean"));
        files.retain(|f| !NOT_ASKED.iter().any(|(name, _)| is(f, name)));
        files.sort();
        let of = files.len();
        let seed = opts.seed.unwrap_or(SEED);
        if !opts.full && opts.filter.is_empty() {
            files = some_of(files, SOME, seed);
        }
        let item = |f: &PathBuf| {
            let name = f.file_stem()?.to_string_lossy().into_owned();
            let args = [&driver, f, &library].map(|p| p.to_string_lossy().into_owned());
            Some(Item {
                id: format!("freed/{name}"),
                task: Task::Cmd(CmdTask {
                    dir: dir.clone(),
                    copy: false,
                    lean_path: vec![],
                    setup: vec![],
                    step: Step {
                        program: Program::Tool(Tool::Lean),
                        args: ["--run".to_string()].into_iter().chain(args).collect(),
                    },
                    expect: vec![],
                    output: OutputMode::Freed,
                    inputs: vec![driver.clone(), f.clone()],
                    timeout: Duration::from_secs(600),
                }),
                cost: 6.0,
                serial: false,
            })
        };
        let items: Vec<Item> = files
            .iter()
            .filter_map(item)
            .filter(|i| opts.selects(&i.id))
            .collect();
        let mut notes = vec![format!(
            "{} of Lean's {of} tests, from seed {seed}",
            items.len()
        )];
        notes.extend(NOT_ASKED.map(|(name, why)| format!("not asked: {name}: {why}")));
        Ok(Prepared {
            items,
            script_tree: None,
            notes,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 003 FR17: a run is right where the program comes to its end and says that the file said the same after the free.
    #[test]
    fn a_file_goes_on_after_a_free() {
        assert_eq!(judge(Exit::Code(0), "the same\n").0, Status::Pass);
        let red = [
            (Exit::Code(0), "3 messages before, 2 after: none\n"),
            (Exit::Code(0), ""),
            (Exit::Signal(7), ""),
            (Exit::Signal(11), "the same\n"),
            (Exit::Code(1), "the same\n"),
            (Exit::Timeout, ""),
        ];
        for (exit, says) in red {
            assert_eq!(judge(exit, says).0, Status::Fail, "{exit:?} {says}");
        }
    }

    /// A seed's files are the same each time, as many as were asked for, and another seed's are others.
    #[test]
    fn a_seed_picks_its_files() {
        let files: Vec<PathBuf> = (0..100).map(|i| PathBuf::from(format!("{i:03}"))).collect();
        let some = some_of(files.clone(), 10, 7);
        assert_eq!(some.len(), 10);
        assert!(some.is_sorted());
        assert_eq!(some, some_of(files.clone(), 10, 7));
        assert_ne!(some, some_of(files.clone(), 10, 8));
        assert_eq!(some_of(files.clone(), 1000, 7), files);
    }
}
