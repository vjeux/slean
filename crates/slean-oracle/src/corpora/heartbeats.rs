//! Per-command heartbeat parity: exact per-command heartbeats are the default-mode
//! compatibility contract (they decide every `maxHeartbeats` error). On a fixed sample (every
//! 20th file of Lean's tests/elab, lean-bench's core programs, and the runtime track's probe),
//! each side runs `data/heartbeat-driver.lean` with `lean --run` (slean as `lean`): it
//! elaborates the file command by command (`Lean.Elab.Frontend.processCommand`, `Elab.async`
//! off) and prints `<line> <command kind> <heartbeats>` per command, then the command's
//! messages. The outputs must be equal; the first differing line names the first command whose
//! heartbeats differ. The probe (`data/heartbeat-probe.lean`) runs as a plain file: each of its
//! `#hb t` commands logs the heartbeats of elaborating `t`.

use super::{Corpus, Options, Prepared};
use crate::corpus::{CmdTask, Ctx, Item, OutputMode, Program, Step, Task, Tool};
use crate::fetch;
use std::path::{Path, PathBuf};
use std::time::Duration;

pub struct Heartbeats;

const DRIVER: &str = include_str!("../../data/heartbeat-driver.lean");
const PROBE: &str = include_str!("../../data/heartbeat-probe.lean");

fn cmd_item(
    id: String,
    dir: &Path,
    args: Vec<String>,
    inputs: Vec<PathBuf>,
    output: OutputMode,
) -> Item {
    Item {
        id,
        task: Task::Cmd(CmdTask {
            dir: dir.to_path_buf(),
            copy: false,
            lean_path: vec![],
            setup: vec![],
            step: Step {
                program: Program::Tool(Tool::Lean),
                args,
            },
            expect: vec![],
            output,
            inputs,
            timeout: Duration::from_secs(1200),
        }),
        cost: 10.0,
        serial: false,
    }
}

/// The first command whose heartbeats differ between two outputs of the driver (and how many
/// differ), or where the two stop elaborating the same commands.
pub fn divergence(reference: &str, slean: &str) -> String {
    // (line, kind, heartbeats) per command line; other lines are the commands' messages.
    let parse = |text: &str| -> Vec<(String, String, Option<i64>)> {
        text.lines()
            .filter_map(|l| {
                let mut w = l.split(' ');
                let (line, kind, hb) = (w.next()?, w.next()?, w.next()?);
                (w.next().is_none() && line.parse::<u64>().is_ok())
                    .then(|| (line.to_string(), kind.to_string(), hb.parse::<i64>().ok()))
            })
            .collect()
    };
    let (a, b) = (parse(reference), parse(slean));
    let mut first = None;
    let mut differing = 0;
    for (x, y) in a.iter().zip(&b) {
        if (&x.0, &x.1) != (&y.0, &y.1) {
            if first.is_none() {
                first = Some(format!(
                    "the commands differ from line {} on (reference `{}`, slean `{}` at line {})",
                    x.0, x.1, y.1, y.0
                ));
            }
            differing += 1;
            break;
        }
        if x.2 != y.2 {
            differing += 1;
            if first.is_none() {
                let (r, s) = (x.2.unwrap_or(0), y.2.unwrap_or(0));
                first = Some(format!(
                    "first divergence: line {} `{}`: reference {r}, slean {s} ({:+})",
                    x.0,
                    x.1,
                    s - r
                ));
            }
        }
    }
    let summary = match first {
        Some(f) => format!("{f}; {differing} of {} commands differ", a.len()),
        None if a.len() != b.len() => format!(
            "the reference elaborates {} commands, slean {}",
            a.len(),
            b.len()
        ),
        None => "same heartbeats; the commands' messages differ".to_string(),
    };
    format!(
        "{summary}\n{}",
        crate::normalize::line_diff(reference, slean, 12)
    )
}

impl Corpus for Heartbeats {
    fn name(&self) -> &'static str {
        "heartbeats"
    }

    fn description(&self) -> &'static str {
        "per-command heartbeat parity on a fixed sample (tests/elab, lean-bench, the runtime probe)"
    }

    fn prepare(&self, ctx: &Ctx, opts: &Options) -> Result<Prepared, String> {
        let lean4 = ctx.work.join("src").join("lean4");
        fetch::git_checkout(
            super::lean_tests::URL,
            super::lean_tests::REV,
            &lean4,
            &ctx.logs,
        )?;
        let lb = ctx.work.join("src").join("lean-bench");
        fetch::git_checkout(
            super::lean_bench::URL,
            super::lean_bench::REV,
            &lb,
            &ctx.logs,
        )?;
        let dir = ctx.work.join("heartbeats");
        std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
        let driver = dir.join("heartbeat-driver.lean");
        crate::cache::write_atomic(&driver, DRIVER.as_bytes())?;
        let probe = dir.join("heartbeat-probe.lean");
        crate::cache::write_atomic(&probe, PROBE.as_bytes())?;
        let mut items = vec![cmd_item(
            "probe".into(),
            &dir,
            vec!["heartbeat-probe.lean".into()],
            vec![probe.clone()],
            OutputMode::Exact,
        )];
        // The sample: every 20th file of tests/elab (run in its directory: some read files next
        // to them), and lean-bench's core programs.
        let mut files: Vec<(String, PathBuf)> = vec![];
        let elab_dir = lean4.join("tests").join("elab");
        let mut elab: Vec<PathBuf> = std::fs::read_dir(&elab_dir)
            .map_err(|e| e.to_string())?
            .flatten()
            .map(|e| e.path())
            .filter(|p| p.extension().is_some_and(|e| e == "lean"))
            .collect();
        elab.sort();
        for p in elab.iter().step_by(20) {
            let name = p.file_name().unwrap().to_string_lossy().to_string();
            files.push((format!("tests/elab/{name}"), p.clone()));
        }
        let mut core: Vec<PathBuf> = std::fs::read_dir(lb.join("core"))
            .map_err(|e| e.to_string())?
            .flatten()
            .map(|e| e.path())
            .filter(|p| p.extension().is_some_and(|e| e == "lean"))
            .collect();
        core.sort();
        for p in core {
            let name = p.file_name().unwrap().to_string_lossy().to_string();
            files.push((format!("lean-bench/core/{name}"), p));
        }
        let mut prelude = vec![];
        for (id, file) in files {
            if !opts.selects(&id) {
                continue;
            }
            let text = std::fs::read_to_string(&file).map_err(|e| e.to_string())?;
            // The driver imports Lean; a `prelude` file builds its own environment.
            if text.lines().any(|l| l.trim() == "prelude") {
                prelude.push(id);
                continue;
            }
            items.push(cmd_item(
                id,
                file.parent().unwrap(),
                vec![
                    "--run".into(),
                    driver.to_string_lossy().to_string(),
                    file.file_name().unwrap().to_string_lossy().to_string(),
                ],
                vec![driver.clone(), file.clone()],
                OutputMode::Heartbeats,
            ));
        }
        items.retain(|i| opts.selects(&i.id));
        let mut notes = vec![
            "each line `<line> <command kind> <heartbeats>` is one command: the first differing line names the first command whose heartbeats differ".to_string(),
        ];
        if !prelude.is_empty() {
            notes.push(format!(
                "left out, `prelude` files (they do not import Init): {}",
                prelude.join(", ")
            ));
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

    #[test]
    fn first_divergence_is_named() {
        let r = "1 Lean.Parser.Command.declaration 100\n2 Lean.Parser.Command.eval 50\n4\n3 Lean.Parser.Command.eoi 5\n";
        let s = "1 Lean.Parser.Command.declaration 100\n2 Lean.Parser.Command.eval 54\n4\n3 Lean.Parser.Command.eoi 6\n";
        let d = divergence(r, s);
        assert!(
            d.starts_with("first divergence: line 2 `Lean.Parser.Command.eval`: reference 50, slean 54 (+4); 2 of 3 commands differ"),
            "{d}"
        );
        let m = divergence(r, &r.replace("\n4\n", "\n5\n"));
        assert!(
            m.starts_with("same heartbeats; the commands' messages differ"),
            "{m}"
        );
    }
}
