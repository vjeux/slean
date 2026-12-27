//! Step 139 (spec 010 FR85): a build of many modules with many theorems. The kernel checks a file's theorems one after the
//! other, and each `by decide +kernel` waits for the one before it on a thread of its own: some hundred threads for each
//! module's `lean` in stock Lean, and all of them in one process here.

use super::left_tasks::run;
use super::{reference_lake, write};
use std::fmt::Write as _;
use std::path::Path;
use std::time::{Duration, Instant};

const MODULES: usize = 160;
const THEOREMS: usize = 250;
/// How many modules are built at once, whatever the machine has.
const AT_ONCE: (&str, &str) = ("LEAN_NUM_THREADS", "44");
/// spec 010 FR93: as if the system allowed a process this many mappings: the build's process has more than half of them in
/// use soon, wherever it runs, and what it says of the modules that it gives another process then. (Its threads have 22,000 on a machine
/// with 174 processors, and had 1,300 to 1,500 on another, where 20,000 were allowed and all modules stayed.)
const FEW_MAPPINGS: (&str, &str) = ("SLEAN_TUNE", "mappings-allowed=2000");
const SAYS_SO: (&str, &str) = ("SLEAN_LOG", "lake-worker");
const APART: &str = "few mappings are left to the process";

/// How long slean's build may take where stock Lean's takes `stock`. (It took more than 14 times as long.)
fn at_most(stock: Duration) -> Duration {
    stock * 5 + Duration::from_secs(10)
}

fn workspace(ws: &Path) -> Result<(), String> {
    write(
        &ws.join("lakefile.toml"),
        "name = \"m\"\ndefaultTargets = [\"M\"]\n\n[[lean_lib]]\nname = \"M\"\nglobs = [\"M.+\"]\n",
    )?;
    for m in 0..MODULES {
        let mut text = String::from("set_option maxRecDepth 100000\n");
        for i in 0..THEOREMS {
            let (n, by) = (format!("M{m}.t{i}"), i + m);
            let _ = writeln!(
                text,
                "theorem {n} : ((List.range 40).map (· * {by})).length = 40 := by decide +kernel"
            );
        }
        write(&ws.join(format!("M/M{m}.lean")), &text)?;
    }
    Ok(())
}

/// What's wrong with the build in `scratch` by `lake`, beside stock Lake's.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let build = |name: &str, lake: &Path, env: &[(&str, &str)], limit| {
        let ws = scratch.join(name);
        workspace(&ws)?;
        let start = Instant::now();
        let (code, out) = run(&ws, &ws.join("log.txt"), lake, &["build"], env, limit)?;
        let took = start.elapsed();
        let last = out.lines().last().unwrap_or_default();
        let said = format!("exit {code:?}, {last}");
        Ok::<_, String>((code == Some(0), took, said, out.matches(APART).count()))
    };
    let stock = reference_lake()?;
    let (built, took, said, _) = build("stock", &stock, &[AT_ONCE], Duration::from_secs(1800))?;
    if !built {
        return Err(format!("stock Lake: {said}"));
    }
    let limit = at_most(took);
    let few = [sysroot, AT_ONCE, FEW_MAPPINGS, SAYS_SO];
    let mut wrong = Vec::new();
    for (name, env, goes_apart) in [
        ("slean", &few[..2], false),
        ("slean-few-mappings", &few[..], true),
    ] {
        let (built, ours, said, apart) = build(name, lake, env, limit)?;
        if !built || goes_apart != (apart > 0) {
            wrong.push(format!(
                "{name}: after {ours:?} of at most {limit:?} ({said}), {apart} modules in other processes; stock Lean: {took:?}"
            ));
        }
    }
    Ok(wrong)
}
