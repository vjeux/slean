//! Edit replay on Lake projects (see `crate::edits`): every sequence of edits is built
//! incrementally and from scratch after each edit, by Lake on the reference side and by
//! `slean build` on slean's.

use super::{Corpus, Options, Prepared};
use crate::corpus::{Ctx, Item, Task};
use crate::edits::{EditsKind, EditsTask, ScriptedEdit};
use crate::fetch;
use std::path::PathBuf;
use std::time::Duration;

/// Sequences per project and edits per sequence.
const SEEDS: u64 = 4;
const STEPS: usize = 6;

pub struct Edits;

/// One project and how to edit it.
struct Project {
    name: &'static str,
    dir: PathBuf,
    library: &'static str,
    editable: Vec<String>,
    target: Option<String>,
    packages: Option<PathBuf>,
    env: Vec<(String, String)>,
    scripted: Vec<ScriptedEdit>,
    seeds: u64,
    steps: usize,
}

fn scripted(module: &str, find: &str, replace: &str, what: &str) -> ScriptedEdit {
    ScriptedEdit {
        module: module.into(),
        find: find.into(),
        replace: replace.into(),
        what: what.into(),
    }
}

impl Corpus for Edits {
    fn name(&self) -> &'static str {
        "edits"
    }

    fn description(&self) -> &'static str {
        "edit replay: incremental builds after random edits against clean builds (slean build)"
    }

    fn prepare(&self, ctx: &Ctx, opts: &Options) -> Result<Prepared, String> {
        let mut projects = vec![];
        // lean-bench's 42-module Lake project: a base, 24 modules importing it, 12 importing two
        // of those, 4 importing three, and a root.
        let lb = ctx.work.join("src").join("lean-bench");
        fetch::git_checkout(
            super::lean_bench::URL,
            super::lean_bench::REV,
            &lb,
            &ctx.logs,
        )?;
        projects.push(Project {
            name: "lake-parallel",
            dir: lb.join("core").join("LakeParallel"),
            library: "LakeParallel",
            editable: vec![],
            target: None,
            packages: None,
            env: vec![],
            scripted: vec![],
            seeds: SEEDS,
            steps: STEPS,
        });
        // A slice of Mathlib with real proofs: the 368-module closure of Mathlib.Order.Basic
        // (module-system files, realized constants, `says`), built from scratch; Mathlib's own
        // dependencies come built from its cache, which is built with CI=1.
        let (mathlib, _) = super::mathlib::prepare_mathlib(ctx)?;
        let ob = "Mathlib.Order.Basic";
        projects.push(Project {
            name: "mathlib-order-basic",
            dir: mathlib.clone(),
            library: "Mathlib",
            editable: [
                ob,
                "Mathlib.Data.Subtype",
                "Mathlib.Order.Defs.LinearOrder",
                "Mathlib.Order.Notation",
            ]
            .iter()
            .map(|s| s.to_string())
            .collect(),
            target: Some(format!("+{ob}")),
            packages: Some(mathlib.join(".lake").join("packages")),
            env: vec![("CI".into(), "1".into())],
            scripted: vec![
                scripted(
                    ob,
                    "simp only [not_or, ← Ne.eq_def] at hne",
                    "simp only [not_or, ← ne_eq] at hne",
                    "prove eq_or_eq_or_eq_of_forall_not_lt_lt with ne_eq instead of Ne.eq_def, which the module then no longer realizes",
                ),
                scripted(
                    ob,
                    "theorem Ne.lt_of_le : a ≠ b → a ≤ b → a < b :=\n  flip lt_of_le_of_ne",
                    "theorem Ne.lt_of_le : a ≠ b → a ≤ b → a < b :=\n  fun h h' => lt_of_le_of_ne h' h",
                    "edit the proof term of Ne.lt_of_le",
                ),
                scripted(
                    ob,
                    "theorem Ne.le_iff_lt (h : a ≠ b) : a ≤ b ↔ a < b := ⟨fun h' ↦ lt_of_le_of_ne h' h, fun h ↦ h.le⟩",
                    "theorem Ne.le_iff_lt (h : b ≠ a) : a ≤ b ↔ a < b := ⟨fun h' ↦ lt_of_le_of_ne h' h.symm, fun h ↦ h.le⟩",
                    "edit the statement of Ne.le_iff_lt (and its proof; the line now exceeds Mathlib's 100-character limit)",
                ),
            ],
            seeds: 2,
            steps: STEPS,
        });
        let mut items = vec![];
        for p in projects {
            let mut kinds: Vec<(String, EditsKind)> = (1..=p.seeds)
                .map(|seed| {
                    (
                        format!("{}/seed-{seed}", p.name),
                        EditsKind::Replay {
                            seed,
                            steps: p.steps,
                        },
                    )
                })
                .collect();
            kinds.push((format!("{}/determinism", p.name), EditsKind::Determinism));
            for (id, kind) in kinds {
                if !opts.selects(&id) {
                    continue;
                }
                items.push(Item {
                    id,
                    task: Task::Edits(EditsTask {
                        project: p.dir.clone(),
                        library: p.library.to_string(),
                        editable: p.editable.clone(),
                        target: p.target.clone(),
                        packages: p.packages.clone(),
                        env: p.env.clone(),
                        scripted: p.scripted.clone(),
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
            notes: vec![
                "every edit of a sequence is followed by an incremental and a clean build; a determinism item per project compares clean builds with one thread and with the default number".into(),
            ],
        })
    }
}
