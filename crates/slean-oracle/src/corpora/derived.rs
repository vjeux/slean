//! Corpora built from other corpora's items or from files of this repository:
//!
//! - `slean-tests`: slean's own dedicated Lean tests (`tests/lean/**/*.lean` of the slean
//!   checkout, e.g. environment branching and realizations, restore rules, parser recovery;
//!   PORT-DESIGN.md 5), each run as `lean -o F.olean F.lean` in a fresh copy of its directory
//!   on both sides; exit status, output and the .olean's bytes compared.
//! - `tc-unifier-traces`: the week-4 checkpoint of PORT-DESIGN.md 6 ("Lean's type class and
//!   unifier trace tests green"): the tests of `lean-tests` whose file sets a type class or
//!   unifier trace option (`trace.Meta.synthInstance…`, `trace.Meta.synthPending`,
//!   `trace.Meta.isDefEq…`), results only.

use super::{Corpus, Options, Prepared};
use crate::corpus::{CmdTask, Ctx, Item, OutputMode, Program, Step, Task, Tool};
use std::path::{Path, PathBuf};
use std::time::Duration;

/// The slean checkout this oracle was built from.
fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .nth(2)
        .expect("crates/slean-oracle sits two levels below the repository root")
        .to_path_buf()
}

fn lean_files(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    let entries = std::fs::read_dir(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    for e in entries.flatten() {
        let p = e.path();
        if p.is_dir() {
            lean_files(&p, out)?;
        } else if p.extension().is_some_and(|x| x == "lean") {
            out.push(p);
        }
    }
    Ok(())
}

pub struct SleanTests;

impl Corpus for SleanTests {
    fn name(&self) -> &'static str {
        "slean-tests"
    }

    fn description(&self) -> &'static str {
        "slean's own Lean tests (tests/lean/**/*.lean of the slean checkout), output compared"
    }

    fn prepare(&self, ctx: &Ctx, opts: &Options) -> Result<Prepared, String> {
        let root = repo_root();
        let mut files = vec![];
        lean_files(&root.join("tests").join("lean"), &mut files)?;
        files.sort();
        // spec 040 FR46: on an all-Rust link (the toolchain's build stamp), a test that runs
        // children with some ports switched off needs the compiled originals: it is left out, named
        // in a note.
        let all_rust = ctx
            .slean
            .as_ref()
            .is_some_and(|s| crate::slean::all_rust_link(&s.bin));
        let mut skipped = vec![];
        let mut items = vec![];
        for f in files {
            let id = f
                .strip_prefix(&root)
                .unwrap_or(&f)
                .to_string_lossy()
                .to_string();
            if !opts.selects(&id) {
                continue;
            }
            if all_rust
                && std::fs::read_to_string(&f).is_ok_and(|t| crate::slean::switches_ports_off(&t))
            {
                skipped.push(id);
                continue;
            }
            let file = f.file_name().unwrap().to_string_lossy().to_string();
            let stem = f.file_stem().unwrap().to_string_lossy().to_string();
            items.push(Item {
                id,
                task: Task::Cmd(CmdTask {
                    dir: f.parent().unwrap().to_path_buf(),
                    // In a fresh copy per side: the run writes the module's .olean, whose bytes
                    // are compared too.
                    copy: true,
                    lean_path: vec![],
                    setup: vec![],
                    step: Step {
                        program: Program::Tool(Tool::Lean),
                        args: vec!["-o".into(), format!("{stem}.olean"), file],
                    },
                    expect: vec![],
                    output: OutputMode::Exact,
                    inputs: vec![f.clone()],
                    // A hang fails its item in 5 minutes instead of stalling a gate for 20 (tactic-meta,
                    // Dec 11: idbg_loop.lean waited on an exited child); slean's own tests take seconds.
                    timeout: Duration::from_secs(300),
                }),
                cost: 10.0,
                serial: false,
            });
        }
        let mut notes = vec![format!(
            "the files of {}: each run as `lean -o F.olean F.lean` in a fresh copy of its directory, output and .olean bytes compared",
            root.join("tests").join("lean").display()
        )];
        if !skipped.is_empty() {
            notes.push(format!(
                "left out on the all-Rust link (they run children with ports switched off, which needs the compiled originals): {}",
                skipped.join(", ")
            ));
        }
        Ok(Prepared {
            items,
            script_tree: None,
            notes,
        })
    }
}

/// The trace options that make a test a type class or unifier trace test.
const TRACE_OPTIONS: &[&str] = &[
    "trace.Meta.synthInstance",
    "trace.Meta.synthPending",
    "trace.Meta.isDefEq",
];

pub struct TcUnifierTraces;

impl Corpus for TcUnifierTraces {
    fn name(&self) -> &'static str {
        "tc-unifier-traces"
    }

    fn description(&self) -> &'static str {
        "the week-4 checkpoint: Lean's tests that trace type class resolution or the unifier"
    }

    fn prepare(&self, ctx: &Ctx, opts: &Options) -> Result<Prepared, String> {
        let all = Options {
            filter: vec![],
            exclude: vec![],
            ..opts.clone()
        };
        let mut p = super::lean_tests::LeanTests.prepare(ctx, &all)?;
        let root = ctx.work.join("src").join("lean4");
        let total = p.items.len();
        p.items.retain(|it| {
            opts.selects(&it.id)
                && std::fs::read_to_string(root.join(&it.id))
                    .is_ok_and(|text| TRACE_OPTIONS.iter().any(|o| text.contains(o)))
        });
        p.notes.push(format!(
            "the {} of lean-tests' {total} tests whose file sets {}",
            p.items.len(),
            TRACE_OPTIONS
                .iter()
                .map(|o| format!("`{o}…`"))
                .collect::<Vec<_>>()
                .join(", ")
        ));
        Ok(p)
    }
}
