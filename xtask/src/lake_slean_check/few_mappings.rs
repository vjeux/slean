//! Step 163 (spec 010 FR93): a project of more modules than half of the mappings that the system allows a process. slean's build has one process for
//! all of them, where stock Lean has one each. It ended with "Cannot allocate memory" in some of them, on machines with memory left, once their
//! files and what else the process has came to 65,530. (No machine that the checks run on has so small a limit: the build is told of one here, and
//! what its process really has is counted all the time.)

use super::{reference_lake, write};
use slean_oracle::toolchain::users_command;
use std::fmt::Write as _;
use std::path::Path;
use std::process::Stdio;
use std::time::{Duration, Instant};

const MODULES: usize = 6_000;
const ALLOWED: usize = 6_000;
/// How many modules are built at once, whatever the machine has.
const AT_ONCE: &str = "16";

fn workspace(ws: &Path) -> Result<(), String> {
    write(
        &ws.join("lakefile.toml"),
        "name = \"m\"\ndefaultTargets = [\"M\"]\n\n[[lean_lib]]\nname = \"M\"\n",
    )?;
    write(&ws.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
    let mut all = String::new();
    for m in 0..MODULES {
        let _ = writeln!(all, "import M.M{m}");
        let text = format!("def m{m} : Nat := {m}\ntheorem m{m}_is : m{m} = {m} := rfl\n");
        write(&ws.join(format!("M/M{m}.lean")), &text)?;
    }
    // (what each module says is asked of each: those that were read as well as those that were mapped)
    let ends: Vec<String> = (0..MODULES).step_by(50).map(|m| format!("m{m}")).collect();
    let sum: usize = (0..MODULES).step_by(50).sum();
    let _ = writeln!(all, "\n#eval ({} : Nat)", ends.join(" + "));
    let _ = writeln!(all, "theorem all : {} = {sum} := rfl", ends.join(" + "));
    write(&ws.join("M.lean"), &all)
}

/// How many mappings the process `pid` has.
fn mappings(pid: u32) -> usize {
    let maps = std::fs::read(format!("/proc/{pid}/maps")).unwrap_or_default();
    maps.iter().filter(|&&b| b == b'\n').count()
}

/// `lake build` in `ws`: whether it was right, what it said last and the most mappings that its process had.
fn build(ws: &Path, lake: &Path, env: &[(&str, &str)]) -> Result<(bool, String, usize), String> {
    let at = |e: std::io::Error| format!("{}: {e}", lake.display());
    let log = ws.join("log.txt");
    let out = std::fs::File::create(&log).map_err(at)?;
    let mut child = users_command(lake)
        .arg("build")
        .current_dir(ws)
        .envs(env.iter().copied())
        .env("LEAN_NUM_THREADS", AT_ONCE)
        .stdin(Stdio::null())
        .stdout(out.try_clone().map_err(at)?)
        .stderr(out)
        .spawn()
        .map_err(at)?;
    let (end, mut most) = (Instant::now() + Duration::from_secs(1800), 0);
    let code = loop {
        if let Some(status) = child.try_wait().map_err(at)? {
            break status.code();
        }
        if Instant::now() > end {
            child.kill().map_err(at)?;
            child.wait().map_err(at)?;
            break None;
        }
        most = most.max(mappings(child.id()));
        std::thread::sleep(Duration::from_millis(20));
    };
    let said = String::from_utf8_lossy(&std::fs::read(&log).map_err(at)?).into_owned();
    let sum: usize = (0..MODULES).step_by(50).sum();
    let is_right = code == Some(0) && said.contains(&format!("M.lean:{}:0: {sum}", MODULES + 2));
    let last = said.lines().rev().take(3).collect::<Vec<_>>().join(" / ");
    Ok((is_right, format!("exit {code:?}, {last}"), most))
}

/// What's wrong with the build in `scratch` by `lake`.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let mut wrong = Vec::new();
    let allowed = format!("mappings-allowed={ALLOWED}");
    let slean = [sysroot, ("SLEAN_TUNE", &allowed)];
    let stock = reference_lake()?;
    for (name, lake, env) in [("slean", lake, &slean[..]), ("stock", &stock, &[])] {
        let ws = scratch.join(name);
        workspace(&ws)?;
        let (is_right, said, most) = build(&ws, lake, env)?;
        if !is_right || most > ALLOWED {
            wrong.push(format!("{name}: {said}; {most} mappings of {ALLOWED}"));
        }
        println!("  {name}: at most {most} mappings in lake's process");
    }
    Ok(wrong)
}
