//! Step 122 (spec 031 FR60): with Lake's artifact cache on, a build after which nothing has changed builds nothing
//! and writes nothing, and each build says what stock Lake's says.

use super::write;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::SystemTime;

/// What `build` said that a user reads: its modules' messages; and the targets it built.
type Said = (Vec<String>, Vec<String>);

/// The files under `dir`, each with its length and when it was written.
fn files(dir: &Path, out: &mut BTreeMap<PathBuf, (u64, Option<SystemTime>)>) {
    for e in std::fs::read_dir(dir).into_iter().flatten().flatten() {
        match e.metadata() {
            Ok(m) if m.is_dir() => files(&e.path(), out),
            Ok(m) => drop(out.insert(e.path(), (m.len(), m.modified().ok()))),
            Err(_) => {}
        }
    }
}

/// What is wrong with a program's builds, first ones, repeated ones, one after an edit and one after the edit is
/// undone, whose modules come out of the cache then.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    let stock = super::reference_lake()?;
    let no_pack: &[(&str, &str)] = &[sysroot, ("SLEAN_PACK", "0")];
    let mut wrong = Vec::new();
    let mut right: Vec<Vec<String>> = Vec::new();
    for (side, lake, env) in [
        ("stock", stock.as_path(), &[] as &[(&str, &str)]),
        ("packs", lake, &no_pack[..1]),
        ("no-packs", lake, no_pack),
    ] {
        let ws = scratch.join(side);
        write(&ws.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
        write(
            &ws.join("lakefile.toml"),
            "name = \"w\"\ndefaultTargets = [\"main\"]\nenableArtifactCache = true\n\n[[lean_lib]]\nname = \"A\"\n\n[[lean_exe]]\nname = \"main\"\nroot = \"Main\"\n",
        )?;
        write(
            &ws.join("Main.lean"),
            "import A\n#eval \"said once\"\ndef main : IO Unit := IO.println a\n",
        )?;
        let build = || -> Result<Said, String> {
            let o = Command::new(lake)
                .arg("build")
                .current_dir(&ws)
                .env("SLEAN_CDN", "0")
                .env("LAKE_CACHE_DIR", ws.join("cache"))
                .env_remove("LAKE_ARTIFACT_CACHE")
                .env_remove("LEAN_SYSROOT")
                .env_remove("SLEAN_PACK")
                .envs(env.iter().copied())
                .output()
                .map_err(|e| format!("{}: {e}", lake.display()))?;
            let text = [o.stdout, o.stderr].map(|t| String::from_utf8_lossy(&t).into_owned());
            if !o.status.success() {
                return Err(format!("{side}: {}\n{}", o.status, text.concat()));
            }
            let lines = |has: &str| {
                let l = text.iter().flat_map(|t| t.lines());
                l.filter(|l| l.contains(has)).map(str::to_string).collect()
            };
            Ok((lines(".lean:"), lines("] Built ")))
        };
        let mut said = Vec::new();
        for (step, a) in ["first", "edited", "undone"].into_iter().zip([1, 2, 1]) {
            write(&ws.join("A.lean"), &format!("def a : Nat := {a}\n"))?;
            said.push(build()?.0);
            // (a build that finds everything done may still write what it was the first to need)
            for n in 2..=4 {
                let state = || {
                    let mut all = BTreeMap::new();
                    files(&ws.join(".lake/build"), &mut all);
                    all
                };
                let before = state();
                let (messages, built) = build()?;
                said.push(messages);
                if !built.is_empty() {
                    wrong.push(format!("{side}, {step}, build {n}: {built:?}"));
                }
                let after = state();
                let wrote: Vec<_> = after
                    .iter()
                    .filter(|(f, s)| before.get(*f) != Some(s))
                    .collect();
                if n > 2 && !wrote.is_empty() {
                    wrong.push(format!("{side}, {step}, build {n} wrote {wrote:?}"));
                }
            }
        }
        if side == "stock" {
            if !wrong.is_empty() || said[0].len() != 1 {
                return Err(format!("stock Lake: {wrong:?}; {said:?}"));
            }
            right = said;
        } else if said != right {
            wrong.push(format!("{side} says {said:?}; stock Lake {right:?}"));
        }
    }
    Ok(wrong)
}
