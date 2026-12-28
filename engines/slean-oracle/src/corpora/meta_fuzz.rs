//! `meta-fuzz` (spec 027 FR71): random questions to `Meta` in random order, thousands in one process, most of them more than once, each in
//! one of sixteen environments in which the same names mean something else, and under other options. The questions are those of a test of
//! ours, whose last command this file writes with numbers of its own.

use super::{Corpus, Options, Prepared};
use crate::corpus::{CmdTask, Ctx, Item, OutputMode, Program, Step, Task, Tool};
use slean_base::random::Random;
use std::time::Duration;

/// The questions, and the command that asks them.
const QUESTIONS: &str =
    include_str!("../../../../tests/lean/meta/random_metavariable_contexts.lean");
const ASKS: &str = "\nrun_cmd ";

/// How many processes ask, and how many questions each.
const PROCESSES: usize = 60;
const EACH: usize = 10_000;

/// The seed when none is given (`--seed`; each full check gives a new one, spec 004 FR82).
const SEED: u64 = 0x5eed_0e1a_b0c4_2026;

/// How many different questions a process draws from, and how large their terms are, by its number's rest: the more there are, the seldomer one
/// comes back, and the more is read between.
const KINDS: [(usize, usize); 4] = [(300, 4), (1000, 6), (3000, 4), (30_000, 5)];

/// Process `i`.
fn program(seed: u64, i: usize) -> String {
    let (what, _) = QUESTIONS.split_once(ASKS).expect("its commands");
    let first = Random::of_case(seed, i as u64).below(1_000_000_000);
    let (most, size) = KINDS[i % KINDS.len()];
    format!(
        "{what}{ASKS}Elab.Command.liftCoreM (MF.inAnyOrder (seed := {first}) (n := {EACH}) (most := {most}) (size := {size}))\n"
    )
}

/// The questions that slean answers otherwise than stock Lean 4.37.0: by asking each of the 34,000 that a process can draw, in each of the
/// sixteen environments with every choice of the constants that come later, under each of the options (53,123,840 in all, but for two that
/// neither side ends). Each by the size of its terms, its number, and the hashes of what stock Lean answers and slean. Where these are one,
/// slean takes fewer names for it: `simp` makes the same `fun` twice, whose type stock Lean works out twice (DIFFERENCES.md, "Generated
/// metavariable and unique IDs").
///
/// Difference-Approved: coordinator, Dec 26 2026. It's a fault of slean's, older than this list, and the entry goes with its repair.
const KNOWN: &[(usize, u64, u64, u64)] = &[
    (
        5,
        21110,
        4_012_710_337_204_312_291,
        4_012_710_337_204_312_291,
    ),
    // (the same question in the environment 5, where a constant has another type and the answer another text)
    (
        5,
        21110,
        17_252_225_819_932_498_981,
        17_252_225_819_932_498_981,
    ),
    // (a projection of `Eq.ndrec` over `Prod.mk`, one in the other, as `ONE_NAME_MORE`'s: two names fewer, or six where an instance has come later.
    // Difference-Approved: coordinator, Dec 28 2026; it goes with the same repair)
    (
        5,
        24464,
        15_199_546_052_126_500_304,
        15_199_546_052_126_500_304,
    ),
];

/// The questions for which slean takes exactly one name more than stock Lean 4.37, with the same answer, whatever that is: by the size of their terms and
/// their number. In each of the sixteen environments, with every choice of the constants that come later and under each of the options: 784 askings of
/// the one, 224 of them one name more and the others as stock Lean's.
///
/// Difference-Approved: coordinator, Dec 28 2026. 1.25.0 took up to five names more there; the entry goes with the repair.
const ONE_NAME_MORE: &[(usize, u64)] = &[(5, 6052)];

/// What a line says of a question.
#[derive(PartialEq, Eq)]
struct Said<'a> {
    /// Its place in the process, its number, its environment and its options, as the line has them.
    asked: &'a str,
    question: u64,
    answer: u64,
    names: u64,
}

impl Said<'_> {
    fn read(line: &str) -> Option<Said<'_>> {
        let (asked, says) = line.split_once(" says ")?;
        let (_, question) = asked.split_once(": ")?;
        let (answer, names) = says.split_once(" with ")?;
        Some(Said {
            asked,
            question: question.split_once(' ')?.0.parse().ok()?,
            answer: answer.parse().ok()?,
            names: names.strip_suffix(" names")?.parse().ok()?,
        })
    }
}

/// Whether stock Lean's line and slean's of the process `id` differ in what is [`KNOWN`] of the question, or [`ONE_NAME_MORE`], and in nothing else.
pub fn is_known(id: &str, theirs: &str, ours: &str) -> bool {
    let process = id
        .strip_prefix("meta-fuzz/Q")
        .and_then(|i| i.strip_suffix(".lean"));
    let Some(i) = process.and_then(|i| i.parse::<usize>().ok()) else {
        return false;
    };
    let (Some(a), Some(b)) = (Said::read(theirs), Said::read(ours)) else {
        return false;
    };
    let (_, size) = KINDS[i % KINDS.len()];
    let as_listed = match a.answer == b.answer {
        true => b.names < a.names,
        false => b.names == a.names,
    };
    let one_more = a.answer == b.answer
        && b.names == a.names + 1
        && ONE_NAME_MORE.contains(&(size, a.question));
    a.asked == b.asked
        && (one_more || as_listed && KNOWN.contains(&(size, a.question, a.answer, b.answer)))
}

pub struct MetaFuzz;

impl Corpus for MetaFuzz {
    fn name(&self) -> &'static str {
        "meta-fuzz"
    }

    fn description(&self) -> &'static str {
        "random questions to Meta in random order in one process, under other environments and options (spec 027 FR71): each answer compared"
    }

    fn prepare(&self, ctx: &Ctx, opts: &Options) -> Result<Prepared, String> {
        let seed = opts.seed.unwrap_or(SEED);
        let root = crate::corpus::dir_of_seed(ctx, "meta-fuzz", seed)?;
        let mut items = vec![];
        for i in 0..PROCESSES {
            let file = format!("Q{i:02}.lean");
            let id = format!("meta-fuzz/{file}");
            if !opts.selects(&id) {
                continue;
            }
            // One directory a process: each side runs in a fresh copy of it.
            let dir = root.join(format!("Q{i:02}"));
            std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
            let path = dir.join(&file);
            std::fs::write(&path, program(seed, i))
                .map_err(|e| format!("{}: {e}", path.display()))?;
            items.push(Item {
                id,
                task: Task::Cmd(CmdTask {
                    dir,
                    copy: true,
                    lean_path: vec![],
                    setup: vec![],
                    step: Step {
                        program: Program::Tool(Tool::Lean),
                        args: vec![file],
                    },
                    expect: vec![],
                    output: OutputMode::Questions,
                    inputs: vec![path],
                    timeout: Duration::from_secs(600),
                }),
                cost: 20.0,
                serial: false,
            });
        }
        Ok(Prepared {
            items,
            script_tree: None,
            notes: vec![format!(
                "{PROCESSES} processes of {EACH} questions each, from seed {seed}, under {}",
                root.display()
            )],
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 027 FR71: a seed's processes ask the same on every run, other things than each other and than another seed's, and nothing but
    /// what their last command says.
    #[test]
    fn a_seeds_questions_are_the_same_on_every_run() {
        assert_eq!(program(SEED, 7), program(SEED, 7));
        assert_ne!(program(SEED, 7), program(SEED + 1, 7));
        assert_ne!(program(SEED, 7), program(SEED, 11));
        assert_eq!(program(SEED, 7).matches(ASKS).count(), 1);
    }

    /// spec 027 FR71: a known question is excused with exactly its two answers: with fewer names where they are one and with as many where they
    /// aren't, in a process of its size. No other question is, nor another answer to it, nor what the other side says.
    #[test]
    fn a_known_question_excuses_itself_alone() {
        for (size, question, theirs, ours) in KNOWN {
            let i = KINDS.iter().position(|(_, s)| s == size).unwrap();
            let line = |question: u64, answer: u64, names: u64| {
                format!("17: {question} in 5 under 3 says {answer} with {names} names")
            };
            let is =
                |i: usize, a: &str, b: &str| is_known(&format!("meta-fuzz/Q{i:02}.lean"), a, b);
            let (a, more) = (line(*question, *theirs, 40), theirs == ours);
            let b = line(*question, *ours, if more { 39 } else { 40 });
            assert!(is(i, &a, &b) && is(i + 4, &a, &b), "{a} | {b}");
            assert!(!is(i, &b, &a), "the other way around: {a} | {b}");
            assert!(!is(i, &a, &line(*question, *ours, 41)));
            assert_eq!(is(i, &a, &line(*question, *ours, 39)), more);
            assert!(!is(i, &a, &line(*question, ours ^ 1, 39)));
            assert!(!is(i, &a, &line(*question, ours ^ 1, 40)));
            assert!(!is(i, &a, &b.replace(" in 5 ", " in 6 ")));
            assert!(!is(i, &a, "17: comes to the limit of heartbeats"));
            assert!(!is(
                i,
                &line(31_000, *theirs, 40),
                &b.replace(&format!("{question} in"), "31000 in")
            ));
            assert!(!is_known("lean-bench/Q01.lean", &a, &b));
        }
    }

    /// spec 027 FR71: a question that's known to take a name more is excused with one name more and the same answer, in a process of its size. Two more
    /// aren't, nor one less, nor another answer or question.
    #[test]
    fn a_known_name_more_excuses_one_name_alone() {
        for (size, question) in ONE_NAME_MORE {
            let i = KINDS.iter().position(|(_, s)| s == size).unwrap();
            let line = |question: u64, answer: u64, names: u64| {
                format!("17: {question} in 5 under 3 says {answer} with {names} names")
            };
            let is =
                |i: usize, a: &str, b: &str| is_known(&format!("meta-fuzz/Q{i:02}.lean"), a, b);
            let (a, b) = (line(*question, 7, 40), line(*question, 7, 41));
            assert!(is(i, &a, &b) && is(i + 4, &a, &b), "{a} | {b}");
            assert!(!is(i, &b, &a), "the other way around: {a} | {b}");
            assert!(!is(i + 1, &a, &b), "a process of another size");
            assert!(!is(i, &a, &line(*question, 7, 42)));
            assert!(!is(i, &a, &line(*question, 8, 41)));
            assert!(!is(i, &a, &b.replace(" in 5 ", " in 6 ")));
            assert!(!is(i, &a, "17: comes to the limit of heartbeats"));
            assert!(!is(i, &line(31_000, 7, 40), &line(31_000, 7, 41)));
            assert!(!is_known("lean-bench/Q01.lean", &a, &b));
        }
    }
}
