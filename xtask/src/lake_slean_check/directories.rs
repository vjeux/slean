//! Step 123 (spec 031 FR66): the directories that a module is built into are there once its job comes to it, before
//! it's the module's turn to run.

use super::write;
use std::path::Path;
use std::process::Command;

/// How many modules, each in a directory of its own.
const OTHERS: usize = 8;

/// What is wrong with a build of a module that waits for the directories of [`OTHERS`] others: another build on the
/// machine holds every lane (spec 031 FR104), so that this one runs one module at a time.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    let lanes = slean_base::Cache::Lanes.dir_in(&scratch.join("cache"));
    std::fs::create_dir_all(&lanes).map_err(|e| format!("{}: {e}", lanes.display()))?;
    let count = 2 * std::thread::available_parallelism().map_or(1, usize::from);
    let held: Vec<std::fs::File> = (0..count)
        .map(|i| {
            let file = std::fs::File::create(lanes.join(format!("lane-{i}")))?;
            file.lock()?;
            Ok(file)
        })
        .collect::<std::io::Result<_>>()
        .map_err(|e| format!("a lane of {}: {e}", lanes.display()))?;
    let stock = super::reference_lake()?;
    let no_pack: &[(&str, &str)] = &[sysroot, ("SLEAN_PACK", "0")];
    let mut wrong = Vec::new();
    for (side, lake, env) in [
        ("stock Lake", stock.as_path(), &[] as &[(&str, &str)]),
        ("slean", lake, &no_pack[..1]),
        ("slean with SLEAN_PACK=0", lake, no_pack),
    ] {
        let ws = scratch.join(side.replace(' ', "-"));
        write(&ws.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
        write(
            &ws.join("lakefile.toml"),
            "name = \"w\"\ndefaultTargets = [\"W\"]\n\n[[lean_lib]]\nname = \"W\"\n",
        )?;
        // (what others wait for is run first)
        write(&ws.join("W/Above.lean"), "import W.Waits\n")?;
        write(&ws.join("W/Top.lean"), "import W.Above\n")?;
        write(
            &ws.join("W/Waits.lean"),
            &format!(
                "#eval show IO Unit from do\n  let mut missing := []\n  for _ in [0:300] do\n    missing ← (List.range {OTHERS}).filterM fun i => return !(← System.FilePath.isDir s!\".lake/build/lib/lean/W/D{{i}}\")\n    if missing.isEmpty then break\n    IO.sleep 100\n  IO.println s!\"missing: {{missing}}\"\n"
            ),
        )?;
        let mut root = String::from("import W.Top\n");
        for i in 0..OTHERS {
            write(
                &ws.join(format!("W/D{i}/M.lean")),
                &format!("def m{i} := {i}\n"),
            )?;
            root += &format!("import W.D{i}.M\n");
        }
        write(&ws.join("W.lean"), &root)?;
        let o = Command::new(lake)
            .arg("build")
            .current_dir(&ws)
            .env("SLEAN_CDN", "0")
            .env("XDG_CACHE_HOME", scratch.join("cache"))
            .env("LEAN_NUM_THREADS", (2 * OTHERS).to_string())
            .env_remove("LEAN_SYSROOT")
            .env_remove("SLEAN_PACK")
            .envs(env.iter().copied())
            .output()
            .map_err(|e| format!("{}: {e}", lake.display()))?;
        let text = String::from_utf8_lossy(&o.stdout);
        if !o.status.success() || !text.contains("missing: []") {
            wrong.push(format!("{side}: {}\n{text}", o.status));
        }
    }
    drop(held);
    Ok(wrong)
}
