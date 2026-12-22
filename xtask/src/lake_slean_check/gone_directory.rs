//! Step 120 (spec 031 FR66): a build whose current directory is removed while it runs ends as stock Lake's does.

use std::path::Path;
use std::time::Duration;

/// The modules that import the one which removes the directory: more than the workers of two threads have places.
const MODULES: usize = 24;

/// `lake -d <workspace> build` in a directory that the first module removes, with two threads: slean's against
/// stock's exit code, modules built and what they say.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    let built = |side: &str, lake: &Path, env: &[(&str, &str)]| -> Result<_, String> {
        let (ws, here) = (
            scratch.join(side).join("ws"),
            scratch.join(side).join("here"),
        );
        std::fs::create_dir_all(&here).map_err(|e| format!("{}: {e}", here.display()))?;
        super::write(&ws.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
        super::write(
            &ws.join("lakefile.toml"),
            "name = \"w\"\ndefaultTargets = [\"M\"]\n\n[[lean_lib]]\nname = \"M\"\nglobs = [\"M.+\"]\n",
        )?;
        super::write(
            &ws.join("M/First.lean"),
            &format!(
                "#eval show IO Unit from IO.FS.removeDirAll {:?}\ndef first : Nat := 1\n",
                here.display().to_string()
            ),
        )?;
        for n in 0..MODULES {
            super::write(
                &ws.join(format!("M/N{n}.lean")),
                &format!("import M.First\n#eval first + {n}\n"),
            )?;
        }
        let ws = ws.display().to_string();
        let args = ["-d", ws.as_str(), "build"];
        let (log, limit) = (scratch.join(side).join("log.txt"), Duration::from_secs(300));
        let (code, out) = super::left_tasks::run(&here, &log, lake, &args, env, limit)?;
        if here.exists() {
            return Err(format!("{side}: {} is still there:\n{out}", here.display()));
        }
        let mut said: Vec<String> = out
            .lines()
            .filter(|l| l.contains(".lean:") || l.starts_with("error: "))
            .map(str::to_string)
            .collect();
        said.sort();
        let built = out.lines().filter(|l| l.contains("] Built ")).count();
        Ok((code, built, said))
    };
    let threads = ("LEAN_NUM_THREADS", "2");
    let stock = built("stock", &super::reference_lake()?, &[threads])?;
    if (stock.0, stock.1, stock.2.len()) != (Some(0), MODULES + 1, MODULES) {
        return Err(format!("stock Lake: {stock:?}"));
    }
    let own = built("slean", lake, &[sysroot, threads])?;
    Ok(match own == stock {
        true => Vec::new(),
        false => vec![format!(
            "{own:?} (no exit code: still running after 5 minutes); stock Lake: {stock:?}"
        )],
    })
}
