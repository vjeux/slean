//! Step 132 (spec 010 FR85): a build of many modules with many theorems. The kernel checks a file's theorems one after the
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
        let last = out.lines().last().unwrap_or_default().to_string();
        Ok::<_, String>((code == Some(0), took, format!("exit {code:?}, {last}")))
    };
    let stock = reference_lake()?;
    let (built, took, said) = build("stock", &stock, &[AT_ONCE], Duration::from_secs(1800))?;
    if !built {
        return Err(format!("stock Lake: {said}"));
    }
    let limit = at_most(took);
    let (built, ours, said) = build("slean", lake, &[sysroot, AT_ONCE], limit)?;
    Ok(match built {
        true => Vec::new(),
        false => vec![format!(
            "after {ours:?} of at most {limit:?} ({said}); stock Lean: {took:?}"
        )],
    })
}
