//! `--traces <class>[,…]` (spec 040 FR94): the `.lean` tests of a corpus, each run directly by
//! `lean` with those trace classes on, its traces compared step by step ([`crate::traces`]).

use super::{Corpus, Options, Prepared};
use crate::corpus::{CmdTask, Ctx, Item, OutputMode, Program, ScriptKind, Step, Task, Tool};
use crate::fetch;
use std::path::{Path, PathBuf};
use std::time::Duration;

/// The corpora `--traces` runs, with the names their trace runs report under, and those on the
/// path slean takes without a trace option.
const NAMES: [(&str, [&str; 2]); 2] = [
    (
        "lean-tests",
        ["lean-tests-traces", "lean-tests-traces-user-path"],
    ),
    (
        "slean-tests",
        ["slean-tests-traces", "slean-tests-traces-user-path"],
    ),
];

/// The piles of Lean's suite whose tests are files `lean` elaborates.
const PILES: [&str; 2] = ["tests/elab", "tests/elab_fail"];

/// A run with its traces on may print far more than the test does.
const TIMEOUT: Duration = Duration::from_secs(240);

pub struct Traced {
    corpus: Box<dyn Corpus>,
    name: &'static str,
    classes: Vec<String>,
    on_user_path: bool,
}

impl Traced {
    pub fn new(
        corpus: Box<dyn Corpus>,
        classes: Vec<String>,
        on_user_path: bool,
    ) -> Result<Traced, String> {
        let name = NAMES
            .iter()
            .find(|(c, _)| *c == corpus.name())
            .map(|(_, n)| n[on_user_path as usize])
            .ok_or_else(|| {
                format!(
                    "--traces compares the traces of {}, not of {}",
                    NAMES.map(|(c, _)| c).join(" and "),
                    corpus.name()
                )
            })?;
        Ok(Traced {
            corpus,
            name,
            classes,
            on_user_path,
        })
    }
}

impl Corpus for Traced {
    fn name(&self) -> &'static str {
        self.name
    }

    fn description(&self) -> &'static str {
        "a corpus's tests with trace classes on, the steps compared"
    }

    fn prepare(&self, ctx: &Ctx, opts: &Options) -> Result<Prepared, String> {
        let p = self.corpus.prepare(ctx, opts)?;
        // The tests run in a copy of their own: some write beside themselves.
        let tree = ctx.work.join("runs").join(self.name);
        fetch::remove_tree(&tree)?;
        let own = super::derived::own_tests();
        if let Some(t) = &p.script_tree {
            for pile in PILES {
                copy_tests(&t.src.join(pile), &tree.join(pile))?;
            }
            fetch::symlink_any(&t.src.join("src"), &tree.join("src")).map_err(|e| e.to_string())?;
        } else {
            copy_tests(&own, &tree.join("lean"))?;
        }
        // As the piles' `run_test.sh` runs them, with one line for each step however long; `olean`,
        // the module written too.
        let args = |file: &str, olean: bool| -> Vec<String> {
            [
                "--root=..",
                "--json",
                "-Dlinter.all=false",
                "-DElab.inServer=true",
                "-Dcompiler.postponeCompile=false",
                "-Dformat.width=1000000",
                "-DmaxTraceChildren=0",
            ]
            .map(str::to_string)
            .into_iter()
            .chain(self.classes.iter().map(|c| format!("-Dtrace.{c}=true")))
            .chain(
                olean
                    .then(|| ["-o".to_string(), format!("{file}.olean")])
                    .into_iter()
                    .flatten(),
            )
            .chain([file.to_string()])
            .collect()
        };
        let total = p.items.len();
        let items: Vec<Item> = p
            .items
            .into_iter()
            .filter_map(|it| {
                let (dir, file, inputs, copy): (PathBuf, String, Vec<PathBuf>, bool) =
                    match &it.task {
                        Task::Script(s) => match &s.kind {
                            ScriptKind::Pile { pile, file }
                                if file.ends_with(".lean")
                                    && PILES.iter().any(|p| pile.as_os_str() == *p) =>
                            {
                                let d = tree.join(pile);
                                let f = d.join(file);
                                (d, file.clone(), vec![f], false)
                            }
                            _ => return None,
                        },
                        Task::Cmd(c) => {
                            let d = tree.join("lean").join(c.dir.strip_prefix(&own).ok()?);
                            let file = c.step.args.last()?.clone();
                            let f = d.join(&file);
                            (d, file, vec![f], c.copy)
                        }
                        _ => return None,
                    };
                Some(Item {
                    task: Task::Cmd(CmdTask {
                        dir,
                        copy,
                        lean_path: vec![],
                        setup: vec![],
                        step: Step {
                            program: Program::Tool(Tool::Lean),
                            args: args(&file, self.on_user_path && copy),
                        },
                        expect: vec![],
                        output: OutputMode::Traces {
                            on_user_path: self.on_user_path,
                        },
                        inputs,
                        timeout: TIMEOUT,
                    }),
                    ..it
                })
            })
            .collect();
        let notes = vec![format!(
            "the {} of {}'s {total} items that are files `lean` elaborates, run with {} on; steps compared",
            items.len(),
            self.corpus.name(),
            self.classes
                .iter()
                .map(|c| format!("`trace.{c}`"))
                .collect::<Vec<_>>()
                .join(", ")
        )];
        Ok(Prepared {
            items,
            script_tree: None,
            notes,
        })
    }
}

/// `src` with each `#guard_msgs … in` blanked out, and the docstring it checks a comment, every
/// position kept: `#guard_msgs` would find the traces among the messages it compares, and take the
/// steps of its failure.
fn without_guard_msgs(src: &str) -> String {
    const WORD: &str = "#guard_msgs";
    let mut out = src.as_bytes().to_vec();
    for (i, _) in src.match_indices(WORD) {
        // The specification in parentheses, if any, then `in`.
        let rest = &src[i + WORD.len()..];
        let spec = rest.trim_start();
        let after = match spec.strip_prefix('(').and_then(|s| s.split_once(')')) {
            Some((_, after)) => after.trim_start(),
            None => spec,
        };
        let Some(tail) = after
            .strip_prefix("in")
            .filter(|t| t.starts_with(char::is_whitespace))
        else {
            continue;
        };
        for b in &mut out[i..src.len() - tail.len()] {
            if *b != b'\n' {
                *b = b' ';
            }
        }
        let before = src[..i].trim_end();
        if before.ends_with("-/")
            && let Some(d) = before.rfind("/--")
        {
            out[d + 2] = b' ';
        }
    }
    String::from_utf8(out).expect("whole characters blanked")
}

/// Copies the test files under `src` to `dest`, without their `#guard_msgs`.
fn copy_tests(src: &Path, dest: &Path) -> Result<(), String> {
    fetch::copy_tree(src, dest, &[])?;
    fn walk(dir: &Path) -> std::io::Result<()> {
        for e in std::fs::read_dir(dir)? {
            let p = e?.path();
            if p.is_dir() {
                walk(&p)?;
            } else if p.extension().is_some_and(|x| x == "lean")
                && let Ok(text) = std::fs::read_to_string(&p)
                && text.contains("#guard_msgs")
            {
                std::fs::write(&p, without_guard_msgs(&text))?;
            }
        }
        Ok(())
    }
    walk(dest).map_err(|e| format!("{}: {e}", dest.display()))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 040 FR94: a trace run's tests have no `#guard_msgs`, which would see the traces, and
    /// every other position is the test's.
    #[test]
    fn guard_msgs_is_blanked_in_place() {
        let src = "/-- info: 1 -/\n#guard_msgs in\n#eval 1\n/-- doc -/\ndef x := 1\n\
                   /-- error -/\n#guard_msgs (drop\n  error) in\n#eval 2 -- `#guard_msgs`\n";
        let out = without_guard_msgs(src);
        assert_eq!(
            out,
            "/-  info: 1 -/\n              \n#eval 1\n/-- doc -/\ndef x := 1\n\
             /-  error -/\n                 \n           \n#eval 2 -- `#guard_msgs`\n"
        );
        assert_eq!(out.len(), src.len());
    }
}
