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

/// Process `i`: the more different questions there are, the seldomer one comes back, and the more is read between.
fn program(seed: u64, i: usize) -> String {
    let (what, _) = QUESTIONS.split_once(ASKS).expect("its commands");
    let first = Random::of_case(seed, i as u64).below(1_000_000_000);
    let (most, size) = [(300, 4), (1000, 6), (3000, 4), (30_000, 5)][i % 4];
    format!(
        "{what}{ASKS}Elab.Command.liftCoreM (MF.inAnyOrder (seed := {first}) (n := {EACH}) (most := {most}) (size := {size}))\n"
    )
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
}
