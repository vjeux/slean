//! Corpora built from other corpora's items or from files of this repository:
//!
//! - `slean-tests`: slean's own dedicated Lean tests (`tests/lean/**/*.lean` of the slean
//!   checkout, e.g. environment branching and realizations, restore rules, parser recovery),
//!   each run as `lean -DmaxErrors=0 -o F.olean F.lean` in a fresh copy of its directory
//!   on both sides; exit status, output and the .olean's bytes compared. A test's modules of its
//!   own (`import M` where `M.lean` is in the test's directory, `M.N` in `M/N.lean`) are compiled
//!   first, each after its own such imports, with the copy on `LEAN_PATH` (spec 040 FR119); they
//!   are not items themselves. Each file of `tests/lean/adversarial/ir/` is also built with
//!   `lake build` as an executable on both sides and run, its exit status and output compared (spec
//!   040 FR92).
//! - `tc-unifier-traces`: the week-4 checkpoint of the port (Lean's type class and
//!   unifier trace tests green): the tests of `lean-tests` whose file sets a type class or
//!   unifier trace option (`trace.Meta.synthInstance…`, `trace.Meta.synthPending`,
//!   `trace.Meta.isDefEq…`), results only.

use super::{Corpus, Options, Prepared};
use crate::corpus::{CmdTask, Ctx, Item, OutputMode, Program, Step, Task, Tool};
use crate::hash::KeyBuilder;
use crate::rebuilds::{Form, RebuildTask};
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
    files_named(dir, "lean", out)
}

/// The files under `dir` with the extension `ext`.
fn files_named(dir: &Path, ext: &str, out: &mut Vec<PathBuf>) -> Result<(), String> {
    let entries = std::fs::read_dir(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    for e in entries.flatten() {
        let p = e.path();
        if p.is_dir() {
            files_named(&p, ext, out)?;
        } else if p.extension().is_some_and(|x| x == ext) {
            out.push(p);
        }
    }
    Ok(())
}

/// spec 040 FR92: the directory whose files are also built and run as executables: the
/// optimizations of compiled code in an executable (whole-module inlining, unboxed layouts,
/// reference counts left out) run on no other path.
const EXECUTABLES: &str = "tests/lean/adversarial/ir";

/// How long an executable, or its build, may take: a program stock Lean finishes in a second that
/// runs on is a failure (Dec 21, 2026: a call moved out of a loop that never made it ran forever
/// in slean's executable).
const EXECUTABLE_TIMEOUT: Duration = Duration::from_secs(120);

/// The item that builds `file` (`stem.lean`) as an executable with each side's `lake build`, in a
/// Lake package of its own under `packages`, and compares what the two executables print and
/// their exit status. The package's directory has a digest of the two files in its name: a run for another version of
/// Lean can have another file of that name, and wrote it over this one's (IR, Dec 27: 4.37 built the older versions'
/// `child_programs.lean`, which ends with an error there).
fn executable_item(id: String, file: &Path, stem: &str, packages: &Path) -> Result<Item, String> {
    let source = std::fs::read(file).map_err(|e| format!("{}: {e}", file.display()))?;
    let mut lakefile =
        format!("name = \"adversarial\"\n\n[[lean_exe]]\nname = \"{stem}\"\nroot = \"{stem}\"\n");
    for also in said_first(&String::from_utf8_lossy(&source), "lean_exe") {
        lakefile += &format!("{also}\n");
    }
    let mut key = KeyBuilder::new("executable-item");
    key.str(&lakefile).str(&String::from_utf8_lossy(&source));
    let package = packages.join(format!("{stem}-{}", &key.finish().hex()[..12]));
    let module = package.join(format!("{stem}.lean"));
    let manifest = package.join("lakefile.toml");
    std::fs::create_dir_all(&package).map_err(|e| format!("{}: {e}", package.display()))?;
    for (path, bytes) in [
        (&module, source.as_slice()),
        (&manifest, lakefile.as_bytes()),
    ] {
        // Written only when it changes: another oracle run may be copying the package.
        if std::fs::read(path).ok().as_deref() != Some(bytes) {
            std::fs::write(path, bytes).map_err(|e| format!("{}: {e}", path.display()))?;
        }
    }
    Ok(Item {
        id,
        task: Task::Cmd(CmdTask {
            dir: package,
            copy: true,
            lean_path: vec![],
            setup: vec![Step {
                program: Program::Tool(Tool::Lake),
                args: vec!["build".into(), stem.to_string()],
            }],
            step: Step {
                program: Program::Exe(PathBuf::from(format!(".lake/build/bin/{stem}"))),
                args: vec![],
            },
            expect: vec![],
            output: OutputMode::Exact,
            inputs: vec![module, manifest],
            timeout: EXECUTABLE_TIMEOUT,
        }),
        cost: 10.0,
        serial: false,
    })
}

/// The modules `file` imports that are files of `dir` (`import M.N` with `dir/M/N.lean`), each
/// after the ones it imports itself, every one once: what a test compiles before it runs
/// (spec 040 FR119). Paths are relative to `dir`, as the test's copy of it runs them.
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

    fn prepare(&self, ctx: &Ctx, opts: &Options) -> Result<Prepared, String> {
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
        let (files, mut left_out) = of_this_lean(files, &root)?;
        let mut items = vec![];
        for f in files.into_iter().filter(|f| !deps.contains(f)) {
            let id = f
                .strip_prefix(&root)
                .unwrap_or(&f)
                .to_string_lossy()
                .to_string();
            let stem = f.file_stem().unwrap().to_string_lossy().to_string();
            let exe_id = format!("{id} (executable)");
            if f.starts_with(root.join(EXECUTABLES)) && opts.selects(&exe_id) {
                let packages = ctx.work.join("src").join("slean-tests-executables");
                items.push(executable_item(exe_id, &f, &stem, &packages)?);
            }
            if !opts.selects(&id) {
                continue;
            }
            let file = f.file_name().unwrap().to_string_lossy().to_string();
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
                        // (All that a test says is compared: Lean leaves out what comes after the hundredth error.)
                        args: vec![
                            "-DmaxErrors=0".into(),
                            "-o".into(),
                            format!("{stem}.olean"),
                            file,
                        ],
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
        let mut scenarios = vec![];
        files_named(&root.join("tests").join("lean"), "scenario", &mut scenarios)?;
        scenarios.sort();
        let (scenarios, also) = of_this_lean(scenarios, &root)?;
        left_out.extend(also);
        for f in scenarios {
            let text = std::fs::read_to_string(&f).map_err(|e| format!("{}: {e}", f.display()))?;
            let steps = text.lines().filter(|l| l.starts_with("--! step")).count();
            for form in [Form::Pack, Form::Olean, Form::Eager] {
                let id = format!(
                    "{} ({})",
                    f.strip_prefix(&root).unwrap_or(&f).display(),
                    form.name()
                );
                if opts.selects(&id) {
                    items.push(Item {
                        id,
                        task: Task::Rebuild(RebuildTask {
                            file: f.clone(),
                            form,
                        }),
                        // (Every scenario in the first form before any in the others, which would wait for the same run
                        // of stock Lean's; and those with the most builds first.)
                        cost: 10.0 * (steps + 1) as f64
                            + if form == Form::Pack { 1000.0 } else { 0.0 },
                        serial: false,
                    });
                }
            }
        }
        let mut notes = vec![format!(
            "the files of {}: each run as `lean -DmaxErrors=0 -o F.olean F.lean` in a fresh copy of its directory, output and .olean bytes compared; those of {EXECUTABLES} also built with `lake build` and run as executables",
            root.join("tests").join("lean").display()
        )];
        notes.extend(left_out);
        Ok(Prepared {
            items,
            script_tree: None,
            notes,
        })
    }
}

/// A Lean version as numbers that compare (`4.36.0`).
pub type Version = (u32, u32, u32);

/// The version that `text` begins with, and what follows it.
pub fn version(text: &str) -> Option<(Version, &str)> {
    let (v, rest) = text.split_once(' ').unwrap_or((text, ""));
    let mut parts = v.split('.').map(|p| p.parse().ok());
    let (major, minor) = (parts.next()??, parts.next()??);
    let patch = parts.next().unwrap_or(Some(0))?;
    Some(((major, minor, patch), rest.trim()))
}

/// spec 040 FR106: the first Lean version a test runs with and why, from a comment before its first line of
/// code: `-- min-lean: 4.34.0 (stock Lean v4.33.1 ends with a segmentation fault)`.
pub fn min_lean(text: &str) -> Option<(Version, &str)> {
    said_first(text, "min-lean").next().and_then(version)
}

/// What a test says of `what` in comments before its first line of code (`-- <what>: …`): from which Lean on it runs
/// ([`min_lean`]), or what its program's `[[lean_exe]]` has besides its name (`-- lean_exe: supportInterpreter = true`).
fn said_first<'a>(text: &'a str, what: &'a str) -> impl Iterator<Item = &'a str> {
    let first = text.lines().map(str::trim);
    first
        .take_while(|l| l.is_empty() || l.starts_with("--"))
        .filter_map(move |l| l.strip_prefix("-- ")?.strip_prefix(what)?.strip_prefix(':'))
        .map(str::trim)
}

/// The files of `files` that run with the Lean of this branch, and a note on each other one ([`min_lean`]).
pub fn of_this_lean(
    files: Vec<PathBuf>,
    root: &Path,
) -> Result<(Vec<PathBuf>, Vec<String>), String> {
    let (this, _) = version(slean_base::lean_release::VERSION).ok_or("no version of Lean")?;
    let (mut kept, mut left_out) = (vec![], vec![]);
    for f in files {
        let text = std::fs::read_to_string(&f).map_err(|e| format!("{}: {e}", f.display()))?;
        match min_lean(&text) {
            Some((from, why)) if this < from => left_out.push(format!(
                "left out, for Lean v{}.{}.{} or later: {} {why}",
                from.0,
                from.1,
                from.2,
                f.strip_prefix(root).unwrap_or(&f).display()
            )),
            _ => kept.push(f),
        }
    }
    Ok((kept, left_out))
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

    /// spec 040 FR119: a test's own modules are found through its imports, each after the ones it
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

    /// spec 040 FR106: a test names the first Lean it runs with, and why, before its first line of code; one
    /// that says it later, or no version, runs with every Lean.
    #[test]
    fn a_test_says_from_which_lean_on_it_runs() {
        let crash = "(stock Lean v4.33.1 crashes)";
        let asking = format!("-- check-output\n\n-- min-lean: 4.34.0 {crash}\nimport Lean\n");
        assert_eq!(min_lean(&asking), Some(((4, 34, 0), crash)));
        assert_eq!(
            min_lean("-- min-lean: 4.37\n--! file A.lean\n"),
            Some(((4, 37, 0), ""))
        );
        assert_eq!(min_lean("import Lean\n-- min-lean: 4.37.0\n"), None);
        assert_eq!(min_lean("-- min-lean: the next one\n"), None);
        let dir = std::env::temp_dir().join(format!("slean-min-lean-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let [old, new] = ["old", "new"].map(|n| dir.join(n).with_extension("lean"));
        std::fs::write(&old, "-- min-lean: 4.1.0\n").unwrap();
        std::fs::write(&new, format!("-- min-lean: 99.0.0 {crash}\n")).unwrap();
        let (kept, left_out) = of_this_lean(vec![old.clone(), new], &dir).unwrap();
        assert_eq!(kept, [old]);
        assert_eq!(
            left_out,
            [format!(
                "left out, for Lean v99.0.0 or later: new.lean {crash}"
            )]
        );
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// spec 040 FR92: an executable item is a Lake package of the file alone, built as the file's first comments say, then
    /// run within its time limit; preparing it again leaves the package's files as they are.
    #[test]
    fn an_adversarial_ir_file_is_also_an_executable() {
        let tmp = std::env::temp_dir().join(format!("slean-exe-item-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        std::fs::create_dir_all(&tmp).unwrap();
        let file = tmp.join("loops.lean");
        let source = "-- lean_exe: supportInterpreter = true\ndef main : IO Unit := pure ()\n-- lean_exe: x\n";
        std::fs::write(&file, source).unwrap();
        let id = "tests/lean/adversarial/ir/loops.lean (executable)".to_string();
        let item = executable_item(id.clone(), &file, "loops", &tmp.join("packages")).unwrap();
        let Task::Cmd(t) = &item.task else {
            panic!("not a command item");
        };
        assert_eq!(item.id, id);
        assert_eq!(t.setup.len(), 1);
        assert_eq!(t.setup[0].args, ["build", "loops"]);
        assert!(
            matches!(&t.step.program, Program::Exe(p) if p == Path::new(".lake/build/bin/loops"))
        );
        assert_eq!(t.timeout, EXECUTABLE_TIMEOUT);
        let lakefile = std::fs::read_to_string(t.dir.join("lakefile.toml")).unwrap();
        let exe = "[[lean_exe]]\nname = \"loops\"\nroot = \"loops\"\nsupportInterpreter = true\n";
        assert!(lakefile.ends_with(exe), "{lakefile}");
        assert_eq!(
            std::fs::read(t.dir.join("loops.lean")).unwrap(),
            std::fs::read(&file).unwrap()
        );
        let written = |p: &str| {
            std::fs::metadata(t.dir.join(p))
                .unwrap()
                .modified()
                .unwrap()
        };
        let before = (written("loops.lean"), written("lakefile.toml"));
        executable_item(id, &file, "loops", &tmp.join("packages")).unwrap();
        assert_eq!(before, (written("loops.lean"), written("lakefile.toml")));
        // Another version's file of that name is in a package of its own.
        let other = tmp.join("other").join("loops.lean");
        std::fs::create_dir_all(tmp.join("other")).unwrap();
        std::fs::write(&other, "def main : IO Unit := throw (.userError \"x\")\n").unwrap();
        let theirs =
            executable_item("other".into(), &other, "loops", &tmp.join("packages")).unwrap();
        let Task::Cmd(theirs) = &theirs.task else {
            panic!("not a command item");
        };
        let there = std::fs::read(theirs.dir.join("loops.lean")).unwrap();
        assert_eq!(there, std::fs::read(&other).unwrap());
        assert_eq!(before, (written("loops.lean"), written("lakefile.toml")));
        let _ = std::fs::remove_dir_all(&tmp);
    }

    /// spec 040 FR106: Lean reads each file of `tests/lean` past its beginning: behind a module's comment an `import` ends the file with an
    /// error, on both sides, and then the test asks nothing. (`errors_recovered.lean` has such an `import` among its errors.)
    #[test]
    fn the_imports_of_a_test_come_first() {
        let mut files = vec![];
        lean_files(&repo_root().join("tests").join("lean"), &mut files).unwrap();
        assert!(files.len() > 1000, "{} files", files.len());
        let late = |f: &PathBuf| {
            let text = std::fs::read_to_string(f).unwrap();
            let of_the_head =
                |w: &str| matches!(w, "module" | "prelude" | "public" | "meta" | "import");
            // (the tokens that begin a line, and those behind them that are words of an `import`)
            let mut behind = false;
            slean_base::lean_text::tokens(&text).any(|t| {
                let line = &text[text[..t.start].rfind('\n').map_or(0, |n| n + 1)..t.start];
                let import = t.is("import") && line.split_whitespace().all(of_the_head);
                behind |= line.is_empty() && !of_the_head(t.text);
                import && behind
            })
        };
        let late: Vec<_> = files.iter().filter(|f| late(f)).collect();
        assert!(
            matches!(&late[..], [f] if f.ends_with("elab/errors_recovered.lean")),
            "{late:?}"
        );
    }

    /// spec 040 FR92: every file of the executables' directory has a `main` to run.
    #[test]
    fn every_adversarial_ir_file_has_a_main() {
        let mut files = vec![];
        lean_files(&repo_root().join(EXECUTABLES), &mut files).unwrap();
        for f in files {
            let text = std::fs::read_to_string(&f).unwrap();
            // (a module's own is `public`)
            let is_main = |l: &str| {
                let l = l.trim_start_matches("public ");
                l.trim_start_matches("unsafe ").starts_with("def main")
            };
            assert!(text.lines().any(is_main), "{}: no `def main`", f.display());
        }
    }
}
