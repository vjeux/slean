//! Corpora built from other corpora's items or from files of this repository:
//!
//! - `slean-tests`: slean's own dedicated Lean tests (`tests/lean/**/*.lean` of the slean
//!   checkout, e.g. environment branching and realizations, restore rules, parser recovery),
//!   each run as `lean -o F.olean F.lean` in a fresh copy of its directory
//!   on both sides; exit status, output and the .olean's bytes compared. A test's modules of its
//!   own (`import M` where `M.lean` is in the test's directory, `M.N` in `M/N.lean`) are compiled
//!   first, each after its own such imports, with the copy on `LEAN_PATH` (spec 040 FR88); they
//!   are not items themselves.
//! - `tc-unifier-traces`: the week-4 checkpoint of the port (Lean's type class and
//!   unifier trace tests green): the tests of `lean-tests` whose file sets a type class or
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
        .expect("engines/slean-oracle sits two levels below the repository root")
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

/// The modules `file` imports that are files of `dir` (`import M.N` with `dir/M/N.lean`), each
/// after the ones it imports itself, every one once: what a test compiles before it runs
/// (spec 040 FR88). Paths are relative to `dir`, as the test's copy of it runs them.
pub fn local_imports(dir: &Path, file: &Path) -> Vec<PathBuf> {
    fn visit(dir: &Path, file: &Path, seen: &mut Vec<PathBuf>, out: &mut Vec<PathBuf>) {
        let Ok(text) = std::fs::read_to_string(file) else {
            return;
        };
        for line in text.lines() {
            // `import M`, `public import M`, `meta import M`, `public meta import M`.
            let mut words = line.split_whitespace();
            let Some(module) = words
                .by_ref()
                .find(|w| !matches!(*w, "public" | "meta" | "private"))
            else {
                continue;
            };
            if module != "import" {
                continue;
            }
            let Some(m) = words.next() else { continue };
            let rel = PathBuf::from(format!("{}.lean", m.replace('.', "/")));
            if seen.contains(&rel) || !dir.join(&rel).is_file() {
                continue;
            }
            seen.push(rel.clone());
            visit(dir, &dir.join(&rel), seen, out);
            out.push(rel);
        }
    }
    let (mut seen, mut out) = (vec![], vec![]);
    visit(dir, file, &mut seen, &mut out);
    out
}

pub struct SleanTests;

impl Corpus for SleanTests {
    fn name(&self) -> &'static str {
        "slean-tests"
    }

    fn description(&self) -> &'static str {
        "slean's own Lean tests (tests/lean/**/*.lean of the slean checkout), output compared"
    }

    fn prepare(&self, _ctx: &Ctx, opts: &Options) -> Result<Prepared, String> {
        let root = repo_root();
        let mut files = vec![];
        lean_files(&root.join("tests").join("lean"), &mut files)?;
        files.sort();
        // A test's own modules run as its setup, not as items.
        let deps: Vec<PathBuf> = files
            .iter()
            .flat_map(|f| {
                let dir = f.parent().unwrap().to_path_buf();
                local_imports(&dir, f).into_iter().map(move |d| dir.join(d))
            })
            .collect();
        let mut items = vec![];
        for f in files.into_iter().filter(|f| !deps.contains(f)) {
            let id = f
                .strip_prefix(&root)
                .unwrap_or(&f)
                .to_string_lossy()
                .to_string();
            if !opts.selects(&id) {
                continue;
            }
            let file = f.file_name().unwrap().to_string_lossy().to_string();
            let stem = f.file_stem().unwrap().to_string_lossy().to_string();
            let dir = f.parent().unwrap().to_path_buf();
            let own = local_imports(&dir, &f);
            let setup = own
                .iter()
                .map(|m| Step {
                    program: Program::Tool(Tool::Lean),
                    args: vec![
                        "-o".into(),
                        m.with_extension("olean").to_string_lossy().to_string(),
                        m.to_string_lossy().to_string(),
                    ],
                })
                .collect();
            let mut inputs = vec![f.clone()];
            inputs.extend(own.iter().map(|m| dir.join(m)));
            items.push(Item {
                id,
                task: Task::Cmd(CmdTask {
                    dir,
                    // In a fresh copy per side: the run writes the module's .olean, whose bytes
                    // are compared too.
                    copy: true,
                    // The copy itself, where the setup writes the test's own modules.
                    lean_path: if own.is_empty() {
                        vec![]
                    } else {
                        vec![PathBuf::from(".")]
                    },
                    setup,
                    step: Step {
                        program: Program::Tool(Tool::Lean),
                        args: vec!["-o".into(), format!("{stem}.olean"), file],
                    },
                    expect: vec![],
                    output: OutputMode::Exact,
                    inputs,
                    // A hang fails its item in 5 minutes instead of stalling a gate for 20 (tactic-meta,
                    // Dec 11: idbg_loop.lean waited on an exited child); slean's own tests take seconds.
                    timeout: Duration::from_secs(300),
                }),
                cost: 10.0,
                serial: false,
            });
        }
        let notes = vec![format!(
            "the files of {}: each run as `lean -o F.olean F.lean` in a fresh copy of its directory, output and .olean bytes compared",
            root.join("tests").join("lean").display()
        )];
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

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 040 FR88: a test's own modules are found through its imports, each after the ones it
    /// imports, once; imports of other modules (the toolchain's) are not.
    #[test]
    fn a_tests_own_modules_are_compiled_first_in_import_order() {
        let dir = std::env::temp_dir().join(format!("slean-local-imports-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("Own")).unwrap();
        std::fs::write(dir.join("Own/Attr.lean"), "import Lean\n").unwrap();
        std::fs::write(
            dir.join("Own/Lemmas.lean"),
            "public import Own.Attr\nimport Lean\n",
        )
        .unwrap();
        std::fs::write(
            dir.join("t.lean"),
            "import Own.Lemmas\nimport Own.Attr\nimport Lean\n-- import Own.Missing\n",
        )
        .unwrap();
        assert_eq!(
            local_imports(&dir, &dir.join("t.lean")),
            [
                PathBuf::from("Own/Attr.lean"),
                PathBuf::from("Own/Lemmas.lean")
            ]
        );
        assert!(local_imports(&dir, &dir.join("Own/Attr.lean")).is_empty());
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
