//! spec 040 FR131: files on which stock Lean itself comes near a limit, or that slean once refused where stock Lean takes them. Each brings
//! the `.olean` files that it needs, as stock Lean wrote them, so that it's asked in the time that it takes, not in that of the project it's
//! from. (Dec 27: the largest public repositories had ten such theorems, some of them refused since the release before; every project that
//! releases had been held against was smaller, and each module of theirs was far from a limit.)
//!
//! They're kept beside what the release tier needs, in `release/hard-files` of the corpus's work directory: `cases.json` and, for each case,
//! a directory with its file and `lib/`, the `.olean` files of the modules that aren't Mathlib's. Mathlib is the workspace that the tier
//! keeps for the version. A case for other versions of Lean than the branch's is left out, and said.
//!
//! Each is asked by itself and, for slean, once more in a process that others run in ([`crate::late`], FR133).

use super::{Corpus, Options, Prepared};
use crate::corpus::{CmdTask, Ctx, Item, OutputMode, Program, Step, Task, Tool};
use serde::Deserialize;
use std::path::{Path, PathBuf};
use std::time::Duration;

pub struct HardFiles;

/// One file: a line of `cases.json`. Stock Lean's answer is kept by the file's text and its command: a case whose `lib/` changes needs
/// another name.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Case {
    name: String,
    /// The file's name in the case's directory.
    file: String,
    /// The Lean versions that it's for.
    lean: Vec<String>,
    /// Whether it needs Mathlib, at the commit of the version's release.
    #[serde(default)]
    mathlib: bool,
    /// What the project's lakefile gives its `lean`.
    #[serde(default)]
    options: Vec<String>,
    /// Where it's from, and what it showed.
    #[allow(dead_code)]
    about: String,
    /// Why slean refuses it still, for one that no release has taken yet: it's named in each report and asked with `--full` alone, so that a run
    /// is red for what got worse.
    known: Option<String>,
}

fn cases(text: &str) -> Result<Vec<Case>, String> {
    let all: Vec<Case> = serde_json::from_str(text).map_err(|e| e.to_string())?;
    for c in &all {
        let says = |text: &str| !text.trim().is_empty();
        if c.lean.is_empty() || !says(&c.about) || !c.known.as_deref().is_none_or(says) {
            return Err(format!(
                "{}: it says which versions it's for, what it showed and, where it's known, why",
                c.name
            ));
        }
    }
    Ok(all)
}

/// The directories of `.olean` files that a built Mathlib workspace has: its own and its packages'.
fn libraries(mathlib: &Path) -> Result<Vec<PathBuf>, String> {
    let lib = |package: &Path| package.join(".lake/build/lib/lean");
    let packages = mathlib.join(".lake/packages");
    let there = std::fs::read_dir(&packages).map_err(|e| format!("{}: {e}", packages.display()))?;
    let mut all: Vec<PathBuf> = there.flatten().map(|p| lib(&p.path())).collect();
    all.sort();
    all.insert(0, lib(mathlib));
    all.retain(|d| d.is_dir());
    Ok(all)
}

impl Corpus for HardFiles {
    fn name(&self) -> &'static str {
        "hard-files"
    }

    fn description(&self) -> &'static str {
        "single files of large projects on which stock Lean comes near a limit, or that slean once refused"
    }

    fn prepare(&self, _: &Ctx, opts: &Options) -> Result<Prepared, String> {
        let kept = super::corpus_dir().join("release");
        let at = kept.join("hard-files");
        let list = at.join("cases.json");
        let text =
            std::fs::read_to_string(&list).map_err(|e| format!("{}: {e}", list.display()))?;
        let version = slean_base::lean_release::VERSION;
        let (mine, others): (Vec<Case>, Vec<Case>) = cases(&text)
            .map_err(|e| format!("{}: {e}", list.display()))?
            .into_iter()
            .partition(|c| c.lean.iter().any(|v| v == version));
        let mathlib = if mine.iter().any(|c| c.mathlib) {
            let commit = slean_base::lean_release::MATHLIB;
            libraries(&kept.join(format!("mathlib-{}", &commit[..12])))?
        } else {
            vec![]
        };
        let known = |c: &&Case| c.known.is_some() && !opts.full;
        let mut items = Vec::new();
        for c in mine.iter().filter(|c| opts.selects(&c.name) && !known(c)) {
            let dir = at.join(&c.name);
            let file = dir.join(&c.file);
            if !file.is_file() {
                return Err(format!("{}: there's no such file", file.display()));
            }
            let mut lean_path = vec![dir.join("lib")];
            lean_path.extend(mathlib.iter().filter(|_| c.mathlib).cloned());
            items.push(Item {
                id: c.name.clone(),
                task: Task::Late(CmdTask {
                    dir,
                    copy: false,
                    lean_path,
                    setup: vec![],
                    step: Step {
                        program: Program::Tool(Tool::Lean),
                        args: c.options.iter().chain([&c.file]).cloned().collect(),
                    },
                    expect: vec![],
                    output: OutputMode::Exact,
                    inputs: vec![file],
                    timeout: Duration::from_secs(1800),
                }),
                cost: 60.0,
                serial: false,
            });
        }
        let mut notes: Vec<String> = mine
            .iter()
            .filter(known)
            .filter_map(|c| Some((c, c.known.as_ref()?)))
            .map(|(c, why)| {
                format!(
                    "refused still, and asked with --full alone: {} ({why})",
                    c.name
                )
            })
            .collect();
        if !others.is_empty() {
            let names: Vec<&str> = others.iter().map(|c| c.name.as_str()).collect();
            notes.push(format!("for other versions of Lean: {}", names.join(", ")));
        }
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

    /// spec 040 FR131: a case says which versions it's for and what it showed, and nothing that the corpus doesn't know.
    #[test]
    fn a_case_says_what_it_is_for() {
        let one = r#"[{"name":"a","file":"A.lean","lean":["4.36.0"],"about":"x"}]"#;
        assert_eq!(cases(one).unwrap().len(), 1);
        for bad in [
            r#"[{"name":"a","file":"A.lean","lean":[],"about":"x"}]"#,
            r#"[{"name":"a","file":"A.lean","lean":["4.36.0"],"about":" "}]"#,
            r#"[{"name":"a","file":"A.lean","lean":["4.36.0"]}]"#,
            r#"[{"name":"a","file":"A.lean","lean":["4.36.0"],"about":"x","option":[]}]"#,
            r#"[{"name":"a","file":"A.lean","lean":["4.36.0"],"about":"x","known":""}]"#,
        ] {
            assert!(cases(bad).is_err(), "{bad}");
        }
    }

    /// spec 040 FR131: what a Mathlib workspace has: its own `.olean` files first, then those of each package that's built.
    #[test]
    fn a_workspace_s_libraries_are_its_own_and_its_packages() {
        let dir = std::env::temp_dir().join(format!("slean-hard-files-{}", std::process::id()));
        let lib = |p: &str| dir.join(p).join(".lake/build/lib/lean");
        for p in ["", ".lake/packages/b", ".lake/packages/a"] {
            std::fs::create_dir_all(lib(p)).unwrap();
        }
        std::fs::create_dir_all(dir.join(".lake/packages/not-built")).unwrap();
        let found = libraries(&dir).unwrap();
        std::fs::remove_dir_all(&dir).unwrap();
        assert_eq!(
            found,
            [lib(""), lib(".lake/packages/a"), lib(".lake/packages/b")]
        );
    }
}
