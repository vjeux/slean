//! Step 165 (spec 031 FR144): a build where the system allows its user few threads and processes. 60 modules run 64 at once, whose threads alone are more
//! than that. The system refuses the build's process one, so it goes on in a new process, and there the modules' own `lean`s are refused theirs.

use super::left_tasks::run;
use super::write;
use std::fmt::Write as _;
use std::path::Path;
use std::time::Duration;

const MODULES: usize = 60;
/// How many modules are built at once, whatever the machine has.
const AT_ONCE: (&str, &str) = ("LEAN_NUM_THREADS", "64");
/// How many threads and processes the user may have, in a user namespace of its own: the machine's others don't count there.
const ALLOWED: &str = "--nproc=100:100";
/// What the build says of a module that's refused one.
const SAYS_SO: (&str, &str) = ("SLEAN_LOG", "lake-worker");
const REFUSED: &str = "the system refuses a module a thread or a process";

/// What's wrong with the build in `ws` by `lake`.
pub(super) fn wrong(ws: &Path, lake: &Path, sysroot: (&str, &str)) -> Result<Vec<String>, String> {
    write(
        &ws.join("lakefile.toml"),
        "name = \"few\"\ndefaultTargets = [\"Few\"]\n\n[[lean_lib]]\nname = \"Few\"\nglobs = [\"Few.+\"]\n",
    )?;
    for m in 0..MODULES {
        let mut text = String::from("import Lean\n");
        for i in 0..30 {
            let _ = writeln!(
                text,
                "theorem t{m}_{i} (a b c : Nat) (h : a ≤ b) : a + c + {i} ≤ b + c + {i} := by omega"
            );
        }
        // (so that as many as may do run beside each other)
        text.push_str("#eval (IO.sleep 300 : IO Unit)\n");
        write(&ws.join(format!("Few/M{m}.lean")), &text)?;
    }
    let lake = lake.to_string_lossy();
    let limited = [
        "--user",
        "--map-root-user",
        "prlimit",
        ALLOWED,
        &lake,
        "build",
    ];
    let env = [sysroot, AT_ONCE, SAYS_SO];
    let (unshare, limit) = (Path::new("unshare"), Duration::from_secs(300));
    let (code, out) = run(ws, &ws.join("log.txt"), unshare, &limited, &env, limit)?;
    let built = out.matches("] Built Few.M").count();
    let refused = out.matches(REFUSED).count();
    let mut wrong = Vec::new();
    if code != Some(0) || built != MODULES {
        let last: Vec<&str> = out.lines().rev().take(12).collect();
        wrong.push(format!(
            "exit {code:?}, {built} of {MODULES} modules built, {refused} times refused:\n{}",
            last.into_iter().rev().collect::<Vec<_>>().join("\n")
        ));
    } else if refused == 0 {
        wrong.push("nothing was refused: the limit isn't one".into());
    }
    Ok(wrong)
}
