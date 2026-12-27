//! spec 040 FR133: a file in a process that others run in. `lake build` runs a module as a session of a process that has run hundreds before it
//! and runs some beside it, and there it has to say what it says in a `lean` of its own.
//!
//! [`check`] asks a command of `lean`'s of stock Lean, of slean by itself, and of slean once more in the middle of others: behind the files of
//! `tests/sessions`, each of which changes something of its process, leaves tasks behind, panics, runs out of stack or ends the process,
//! behind a crowd of ordinary files, and then [`COPIES`] times at once. Beside it runs [`OBSERVER`], as often: of what the others changed a case
//! notices only what it needs, its stack say, and that one looks for all of it.

use crate::corpus::{self, CmdTask, Ctx, Item, ItemResult, Status};
use crate::process::{Exit, Spec};
use crate::workers::{Alone, Said};
use std::path::{Path, PathBuf};

/// How many sessions the file has at once.
const COPIES: usize = 8;

/// The file that says what it finds of all that those of `tests/sessions` change.
const OBSERVER: &str = "tests/sessions/found/what_the_others_left.lean";

/// Slean's own checkout, which this oracle was built from.
fn repo_root() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .nth(2)
        .expect("engines/slean-oracle sits two levels below the repository root")
}

/// The `.lean` files in the directory `dir` of the checkout, by their names.
fn files(dir: &str) -> Result<Vec<PathBuf>, String> {
    let dir = repo_root().join(dir);
    let there = std::fs::read_dir(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let mut all: Vec<PathBuf> = there.flatten().map(|e| e.path()).collect();
    all.retain(|p| p.extension().is_some_and(|x| x == "lean"));
    all.sort();
    match all.is_empty() {
        true => Err(format!("{}: no file", dir.display())),
        false => Ok(all),
    }
}

/// How the file at `path` says that it ends (`-- ends: 0 changed`): with which exit code, and what's among what it says, so that one
/// that does nothing any more is seen.
fn ends(path: &Path) -> Result<(i32, String), String> {
    let at = |why: &str| format!("{}: {why}", path.display());
    let text = std::fs::read_to_string(path).map_err(|e| at(&e.to_string()))?;
    let line = text.lines().find_map(|l| l.strip_prefix("-- ends: "));
    let line = line.ok_or_else(|| at("it doesn't say how it ends"))?;
    let (code, says) = line.split_once(' ').unwrap_or((line, ""));
    let code = code.parse().map_err(|_| at("no exit code"))?;
    Ok((code, says.to_string()))
}

/// What's wrong with how the changing files `asked` ended, by their name: one may ask for a process of its own instead ([`Said::Apart`]).
fn not_as_they_say(asked: &[PathBuf], said: &[Said]) -> Result<Vec<String>, String> {
    let mut wrong = vec![];
    for (path, said) in asked.iter().zip(said) {
        let (code, says) = ends(path)?;
        let name = path.file_name().unwrap_or_default().to_string_lossy();
        match said {
            Said::Ran { exit, output } if *exit != code || !output.contains(&says) => wrong.push(
                format!("{name} ends with exit code {exit}, and not {code} and {says:?}: {output}"),
            ),
            Said::Lost => wrong.push(format!("the process ended while it ran {name}")),
            _ => {}
        }
    }
    Ok(wrong)
}

/// What's wrong with `said`, the answers of the file's sessions, where a `lean` of its own ends with `exit` and says `output`.
fn unlike_alone(exit: &Exit, output: &str, whose: &str, said: &[Said]) -> Vec<String> {
    let mut wrong: Vec<(String, usize)> = vec![];
    for one in said {
        let what = match one {
            Said::Ran {
                exit: code,
                output: says,
            } => {
                if Exit::Code(*code) == *exit && crate::normalize::same_output(output, says) {
                    continue;
                }
                let diff = crate::normalize::line_diff(output, says, 20);
                format!("exit code {code}, and by itself {exit} (- by itself, + here):\n{diff}")
            }
            Said::Apart(why) => format!("it isn't run there: {why}"),
            Said::Lost => "the process ended".to_string(),
        };
        match wrong.iter_mut().find(|(w, _)| *w == what) {
            Some((_, n)) => *n += 1,
            None => wrong.push((what, 1)),
        }
    }
    let of = said.len();
    wrong
        .into_iter()
        .map(|(what, n)| format!("{n} of {of} late sessions{whose}: {what}"))
        .collect()
}

/// Checks `t`, a command of `lean`'s that writes nothing where it runs, as [`corpus::check_cmd`] does, and then in the middle of others.
pub fn check(ctx: &Ctx, item: &Item, t: &CmdTask) -> Result<ItemResult, String> {
    let mut res = corpus::check_cmd(ctx, item, t)?;
    if ctx.slean.is_none() || res.status != Status::Pass {
        return Ok(res);
    }
    let (alone, _) = corpus::run_cmd_side_with(ctx, item, t, true, false)?;
    let (bin, _) = corpus::cmd_side(ctx, true)?;
    // (what runs beside the file writes where it's run: a directory of its own, in which the case's files are links)
    let dir = ctx.work.join("runs").join("late").join(format!(
        "{}-{}",
        std::process::id(),
        corpus::item_key(&item.id)
    ));
    crate::fetch::remove_tree(&dir)?;
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    for e in std::fs::read_dir(&t.dir).map_err(|e| format!("{}: {e}", t.dir.display()))? {
        let e = e.map_err(|e| e.to_string())?;
        crate::fetch::symlink_any(&e.path(), &dir.join(e.file_name()))
            .map_err(|e| format!("{}: {e}", dir.display()))?;
    }
    let spec = corpus::cmd_step_spec(t, &t.step, &bin, &dir)?;
    let spec: Spec = match &ctx.slean {
        Some(slean) => slean.apply(spec),
        None => spec,
    };
    let own: Vec<String> = t.step.args.clone();
    let of = |paths: &[PathBuf]| -> Vec<Vec<String>> {
        let args = |p: &PathBuf| vec![p.to_string_lossy().into_owned()];
        paths.iter().map(args).collect()
    };
    let crowd = files("tests/lean/elab")?;
    let changing = files("tests/sessions")?;
    let log = ctx.log("slean-late", &item.id);
    // (what the observer says by itself is stock Lean's, too, or it's no measure)
    let observer = repo_root().join(OBSERVER);
    let (stock, _) = corpus::cmd_side(ctx, false)?;
    let by_itself = |bin: &Path| -> Result<(Exit, String), String> {
        let mut spec = corpus::cmd_step_spec(t, &t.step, bin, &dir)?;
        spec.args = vec![observer.clone().into_os_string()];
        let (out, err) = (dir.join("observer.out"), dir.join("observer.err"));
        let ran = crate::process::run_split(&spec, &out, &err)?;
        let read = |p: &Path| std::fs::read(p).map_err(|e| format!("{}: {e}", p.display()));
        let wrote = [read(&out)?, read(&err)?].concat();
        Ok((ran.exit, String::from_utf8_lossy(&wrote).into_owned()))
    };
    let (found, stock) = (by_itself(&bin)?, by_itself(&stock)?);
    if found.0 != stock.0 || !crate::normalize::same_output(&stock.1, &found.1) {
        res.status = Status::Fail;
        let diff = crate::normalize::line_diff(&stock.1, &found.1, 20);
        res.detail = format!("{OBSERVER} says something else than stock Lean, by itself:\n{diff}");
        return Ok(res);
    }
    let mut worker = Alone::start(&spec, COPIES, &log)?;
    // (the crowd behind them: threads that were there before a file changed something keep what they have, and it's the later ones that show it)
    let changed = worker.ask(of(&changing));
    let _ = worker.ask(of(&crowd));
    let observers = of(&vec![observer; COPIES]);
    let late = worker.ask(vec![own; COPIES].into_iter().chain(observers).collect());
    let (late, looked) = late.split_at(COPIES);
    worker.finish();
    crate::fetch::remove_tree(&dir)?;
    let mut wrong = not_as_they_say(&changing, &changed)?;
    wrong.extend(unlike_alone(&alone.exit, &alone.output, "", late));
    wrong.extend(unlike_alone(&found.0, &found.1, " of the observer", looked));
    if !wrong.is_empty() {
        res.status = Status::Fail;
        res.detail = format!(
            "right by itself, and in a process that others run in (spec 040 FR133):\n{}",
            wrong.join("\n")
        );
    }
    Ok(res)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ran(exit: i32, output: &str) -> Said {
        let output = output.to_string();
        Said::Ran { exit, output }
    }

    /// spec 040 FR133: each file that changes something of its process says how it ends, and one that ends otherwise is named, or that
    /// the process ended with it; one that wants a process of its own is right.
    #[test]
    fn a_file_that_changes_something_ends_as_it_says() {
        let all = files("tests/sessions").unwrap();
        let as_said: Vec<Said> = all
            .iter()
            .map(|p| ends(p).unwrap())
            .map(|(code, says)| ran(code, &format!("a line\n{says}\n")))
            .collect();
        assert_eq!(not_as_they_say(&all, &as_said).unwrap(), [""; 0]);
        let at = |name: &str| all.iter().position(|p| p.ends_with(name)).unwrap();
        for (name, said) in [
            ("stacks.lean", ran(0, "nothing")),
            ("exit.lean", ran(0, "")),
            ("overflow.lean", Said::Lost),
        ] {
            let mut other = as_said.clone();
            other[at(name)] = said;
            let wrong = not_as_they_say(&all, &other).unwrap();
            assert!(wrong.len() == 1 && wrong[0].contains(name), "{wrong:?}");
        }
        let mut apart = as_said;
        apart[at("memory.lean")] = Said::Apart("it needs a process of its own".into());
        assert_eq!(not_as_they_say(&all, &apart).unwrap(), [""; 0]);
    }

    /// spec 040 FR133: how each of them says that it ends is how it ends in a `lean` of stock Lean's. (They are no files for `oracle slean-tests`, which
    /// compares all that's said: where a stack is full, stock Lean names each call of the interpreter's, and slean has compiled code there; and a task
    /// that was left prints by the clock.)
    #[test]
    fn each_of_them_ends_as_it_says_by_itself_too() {
        let Some(stock) = slean_test_env::stock_lean() else {
            return;
        };
        let lean = stock.join("bin/lean");
        let dir = std::env::temp_dir().join(format!("slean-late-ends-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let ran_alone = |p: &PathBuf| -> Said {
            let log = dir.join(p.file_name().unwrap()).with_extension("log");
            let spec = Spec::new(&lean, &dir).arg(p);
            let exit = crate::process::run(&crate::toolchain::clean_env(spec), &log)
                .unwrap()
                .exit;
            // (a signal ends a session of a worker with 128 and its number)
            let code = match exit {
                Exit::Code(code) => code,
                Exit::Signal(signal) => 128 + signal,
                other => panic!("{}: {other}", p.display()),
            };
            ran(
                code,
                &String::from_utf8_lossy(&std::fs::read(&log).unwrap()),
            )
        };
        let all = files("tests/sessions").unwrap();
        let said: Vec<Said> = std::thread::scope(|s| {
            let asked: Vec<_> = all.iter().map(|p| s.spawn(|| ran_alone(p))).collect();
            asked.into_iter().map(|a| a.join().unwrap()).collect()
        });
        std::fs::remove_dir_all(&dir).unwrap();
        assert_eq!(not_as_they_say(&all, &said).unwrap(), [""; 0]);
    }

    /// spec 040 FR133: the file that looks for what the others change notices each of them. Behind another's commands in one file it finds what
    /// it would find in a session that everything had come to from the one before; stock Lean says more of the two together than of each.
    #[test]
    fn the_file_that_looks_notices_what_each_of_the_others_changes() {
        let Some(stock) = slean_test_env::stock_lean() else {
            return;
        };
        let lean = stock.join("bin/lean");
        let dir = std::env::temp_dir().join(format!("slean-late-looks-{}", std::process::id()));
        let read = |p: &Path| std::fs::read_to_string(p).unwrap();
        let looks = read(&repo_root().join(OBSERVER));
        let imports = |l: &&str| *l == "module" || l.contains("import ") && !l.starts_with("--");
        let commands = |text: &str| -> String {
            let lines = text.lines().filter(|l| !imports(l));
            lines.map(|l| format!("{l}\n")).collect()
        };
        // what stock Lean says of the commands of `first`, and of `second`'s behind them, which are at the same place in every file
        let says = |to: &str, first: &str, second: &str| -> (String, Vec<String>) {
            let mut text = String::new();
            for l in looks.lines().chain(first.lines()).filter(imports) {
                if !text.lines().any(|there| there == l) {
                    text += &format!("{l}\n");
                }
            }
            text += &commands(first);
            text += &"\n".repeat(80 - text.lines().count());
            let dir = dir.join(to);
            std::fs::create_dir_all(&dir).unwrap();
            std::fs::write(dir.join("both.lean"), text + &commands(second)).unwrap();
            let spec = Spec::new(&lean, &dir).arg("both.lean");
            let spec = crate::toolchain::clean_env(spec).env("LEAN_BACKTRACE", "0");
            let log = dir.join("both.log");
            let exit = crate::process::run(&spec, &log).unwrap().exit;
            let wrote = String::from_utf8_lossy(&std::fs::read(&log).unwrap()).into_owned();
            (exit.to_string(), wrote.lines().map(String::from).collect())
        };
        let by_itself = says("looks", "", &looks);
        assert_eq!(by_itself.0, "exit code 0", "{by_itself:?}");
        let unnoticed = |p: &PathBuf| -> Option<String> {
            let name = p.file_name().unwrap().to_string_lossy().into_owned();
            let mut both = says(&format!("both-{name}"), &read(p), &looks);
            let mut each = says(&format!("alone-{name}"), &read(p), "");
            each.1.extend(by_itself.1.iter().cloned());
            both.1.sort();
            each.1.sort();
            (both == each).then_some(name)
        };
        let all = files("tests/sessions").unwrap();
        let unnoticed: Vec<String> = std::thread::scope(|s| {
            let asked: Vec<_> = all.iter().map(|p| s.spawn(|| unnoticed(p))).collect();
            asked
                .into_iter()
                .filter_map(|a| a.join().unwrap())
                .collect()
        });
        std::fs::remove_dir_all(&dir).unwrap();
        // (it changes nothing: its process goes on behind a panic)
        assert_eq!(unnoticed, ["panic.lean"]);
    }

    /// spec 040 FR133: every late session says what the file says by itself; another exit code, another word, one that isn't run there and the
    /// end of the process are wrong, each once with how many there were.
    #[test]
    fn a_late_session_that_says_something_else_is_wrong() {
        let alone = |said: &[Said]| unlike_alone(&Exit::Code(0), "A.lean:1:0: fine\n", "", said);
        let same = ran(0, "A.lean:1:0: fine\n");
        assert_eq!(alone(&vec![same.clone(); 8]), [""; 0]);
        for other in [
            ran(1, "A.lean:1:0: fine\n"),
            ran(0, "A.lean:1:0: error: maximum recursion depth\n"),
            Said::Apart("the worker retires".into()),
            Said::Lost,
        ] {
            let wrong = alone(&[same.clone(), other.clone(), same.clone(), other]);
            assert!(
                wrong.len() == 1 && wrong[0].starts_with("2 of 4 late sessions: "),
                "{wrong:?}"
            );
        }
    }
}
