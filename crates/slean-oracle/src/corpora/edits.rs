//! Edit replay on Lake projects (see `crate::edits`): every sequence of edits is built
//! incrementally and from scratch after each edit, by Lake on the reference side and by
//! `slean build` on slean's.

use super::{Corpus, Options, Prepared};
use crate::corpus::{Ctx, Item, Task};
use crate::edits::{EditsKind, EditsTask};
use crate::fetch;
use std::time::Duration;

/// Sequences per project and edits per sequence.
const SEEDS: u64 = 4;
const STEPS: usize = 6;

pub struct Edits;

impl Corpus for Edits {
    fn name(&self) -> &'static str {
        "edits"
    }

    fn description(&self) -> &'static str {
        "edit replay: incremental builds after random edits against clean builds (slean build)"
    }

    fn prepare(&self, ctx: &Ctx, opts: &Options) -> Result<Prepared, String> {
        // lean-bench's 42-module Lake project: a base, 24 modules importing it, 12 importing two
        // of those, 4 importing three, and a root.
        let lb = ctx.work.join("src").join("lean-bench");
        fetch::git_checkout(
            super::lean_bench::URL,
            super::lean_bench::REV,
            &lb,
            &ctx.logs,
        )?;
        let projects = [(
            "lake-parallel",
            lb.join("core").join("LakeParallel"),
            "LakeParallel",
        )];
        let mut items = vec![];
        for (name, dir, library) in projects {
            let mut kinds: Vec<(String, EditsKind)> = (1..=SEEDS)
                .map(|seed| {
                    (
                        format!("{name}/seed-{seed}"),
                        EditsKind::Replay { seed, steps: STEPS },
                    )
                })
                .collect();
            kinds.push((format!("{name}/determinism"), EditsKind::Determinism));
            for (id, kind) in kinds {
                if !opts.selects(&id) {
                    continue;
                }
                items.push(Item {
                    id,
                    task: Task::Edits(EditsTask {
                        project: dir.clone(),
                        library: library.to_string(),
                        kind,
                        timeout: Duration::from_secs(1800),
                    }),
                    cost: 100.0,
                    serial: false,
                });
            }
        }
        Ok(Prepared {
            items,
            script_tree: None,
            notes: vec![format!(
                "{SEEDS} sequences of {STEPS} edits per project, every edit followed by an incremental and a clean build; and a determinism check per project (clean builds with one thread and with the default number)"
            )],
        })
    }
}
