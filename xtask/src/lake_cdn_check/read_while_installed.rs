//! Step 17 of `lake-cdn-check` (spec 017 FR83, spec 035 FR22): a `lean` that has imported a package's pack, and that makes a theorem's proof
//! only when somebody reads it, reads on whatever is installed over the package meanwhile: each install puts another file in the pack's
//! place, and the one that it has open stays what it was.

use super::downloads::Setting;
use super::{command_in, copy_tree, run_in, write};
use std::path::Path;
use std::time::{Duration, Instant};

/// Says that the package is imported, waits until it's told to go on, and prints the proofs of two of its theorems.
const WAITS: &str = "import Lean
import Dep
open Lean Elab Command

run_cmd do
  IO.FS.writeFile \"imported\" \"\"
  while !(← System.FilePath.pathExists \"go\") do IO.sleep 5
  for c in [`Dep.uses, `Dep.limit_eq] do
    let some (.thmInfo v) := (← getEnv).find? c | throwError \"no theorem {c}\"
    logInfo m!\"{c}: {v.value}\"
";

/// What is installed, and how: each `lake` that runs while the other one waits, with the channel that it takes the package from.
struct Install<'a> {
    what: &'static str,
    channel: &'a str,
    /// Whether the raw pack that an earlier install left in the cache is there (spec 035 FR24).
    kept: bool,
}

/// What went wrong.
pub(super) fn wrong(on: &Setting<'_>) -> Result<Vec<String>, String> {
    let scratch = on.scratch.join("while-installed");
    let ws = scratch.join("ws");
    copy_tree(on.template, &ws)?;
    write(&ws.join("Waits.lean"), WAITS)?;
    let (cache, log) = (scratch.join("cache"), scratch.join("cdn.log"));
    let (cache_s, log_s) = (
        cache.display().to_string(),
        format!("cdn={}", log.display()),
    );
    let of = |channel: &Path| format!("file://{}", channel.display());
    let (now, old) = (of(&on.channel.now), of(&on.channel.old));
    let env = |channel| {
        [
            ("SLEAN_CDN", channel),
            ("SLEAN_LOG", log_s.as_str()),
            ("XDG_CACHE_HOME", cache_s.as_str()),
            // (whatever file system this is on)
            ("SLEAN_DEBUG", "terms-late"),
        ]
    };
    let first = run_in(&ws, on.lake, &["build"], &env(&now))?;
    if first.code != 0 {
        return Ok(vec![format!(
            "the first build:\n{}{}",
            first.out, first.err
        )]);
    }
    let pack = ws
        .join(".lake/packages/dep/.lake/build/lib/lean")
        .join(slean_pack::cdn::install::PACK_FILE);
    let is = || slean_olean::file::open(&pack).map(|f| f.place()).ok();
    let mut wrong = Vec::new();
    let installs = [
        Install {
            what: "the same object, its raw pack linked from the cache",
            channel: &now,
            kept: true,
        },
        Install {
            what: "the same object, unpacked again",
            channel: &now,
            kept: false,
        },
        Install {
            what: "another object of the same package",
            channel: &old,
            kept: false,
        },
    ];
    for Install {
        what,
        channel,
        kept,
    } in installs
    {
        // (its own install, so that each begins with the package as the first channel has it)
        for file in ["imported", "go"] {
            let _ = std::fs::remove_file(ws.join(file));
        }
        run_in(&ws, on.lake, &["clean", "dep"], &env(&now))?;
        run_in(&ws, on.lake, &["build"], &env(&now))?;
        let before = is();
        let mut waits = command_in(&ws, on.lake, &["env", "lean", "Waits.lean"], &env(&now));
        let waits = waits
            .stdout(std::process::Stdio::piped())
            .stderr(std::process::Stdio::piped())
            .spawn()
            .map_err(|e| e.to_string())?;
        let since = Instant::now();
        while !ws.join("imported").is_file() && since.elapsed() < Duration::from_secs(120) {
            std::thread::sleep(Duration::from_millis(5));
        }
        if !kept {
            let _ = std::fs::remove_dir_all(&cache);
        }
        let clean = run_in(&ws, on.lake, &["clean", "dep"], &env(channel))?;
        let build = run_in(&ws, on.lake, &["build"], &env(channel))?;
        let after = is();
        write(&ws.join("go"), "")?;
        let said = waits.wait_with_output().map_err(|e| e.to_string())?;
        let out = String::from_utf8_lossy(&said.stdout);
        let err = String::from_utf8_lossy(&said.stderr);
        let read_on = said.status.code() == Some(0)
            && out.contains("Dep.uses: Dep.limit_eq")
            && out.contains("Dep.limit_eq: ");
        let installed = clean.code == 0 && before.is_some() && after.is_some() && before != after;
        if !read_on || !installed {
            wrong.push(format!(
                "{what}: another file in its place: {installed}; the one that waited: {:?}\n{out}{err}\nthe build: {}{}",
                said.status, build.out, build.err
            ));
        }
    }
    Ok(wrong)
}
