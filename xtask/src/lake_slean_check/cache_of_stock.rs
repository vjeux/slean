//! Step 122 (spec 015 FR77): a precompiled library of the module system whose files stock Lake, or slean under
//! `SLEAN_PACK=0`, has put into Lake's artifact cache, where each is called after the hash of its contents: slean
//! runs its code from there, and no other's. The same under `SLEAN_PACK=0` where slean's default mode has filled it too,
//! whose entries name no C file (spec 031 FR128).

use super::write;
use std::path::{Path, PathBuf};
use std::process::Command;

/// The files of `cache` that end in `ext`, sorted.
fn artifacts(cache: &Path, ext: &str) -> Vec<PathBuf> {
    let all = std::fs::read_dir(cache.join("artifacts"))
        .into_iter()
        .flatten();
    let mut all: Vec<_> = all.flatten().map(|e| e.path()).collect();
    all.retain(|f| f.to_string_lossy().ends_with(ext));
    all.sort();
    all
}

/// What is wrong with the builds by `lake` of a true claim and a false one about a function in the library.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    let stock = super::reference_lake()?;
    let (ws, cache) = (scratch.join("w"), scratch.join("cache"));
    write(&ws.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
    write(
        &ws.join("lakefile.toml"),
        "name = \"w\"\nenableArtifactCache = true\nleanOptions.experimental.module = true\n\n[[lean_lib]]\nname = \"P\"\nprecompileModules = true\n\n[[lean_lib]]\nname = \"Claims\"\nroots = [\"True\", \"False\"]\n",
    )?;
    write(&ws.join("P.lean"), "module\npublic import P.Base\n")?;
    for (name, value) in [("True", 2), ("False", 3)] {
        let claim = format!("import P\ntheorem claim : value 1 = {value} := by native_decide\n");
        write(&ws.join(format!("{name}.lean")), &claim)?;
    }
    let build = |lake: &Path, what: &str, env: &[(&str, &str)]| -> Result<(bool, String), String> {
        let o = Command::new(lake)
            .args(["build", what])
            .current_dir(&ws)
            .env("SLEAN_CDN", "0")
            .env("LAKE_CACHE_DIR", &cache)
            .env_remove("LAKE_ARTIFACT_CACHE")
            .env_remove("LEAN_SYSROOT")
            .env_remove("SLEAN_PACK")
            .envs(env.iter().copied())
            .output()
            .map_err(|e| format!("{}: {e}", lake.display()))?;
        let text = [o.stdout, o.stderr].map(|t| String::from_utf8_lossy(&t).into_owned());
        Ok((o.status.success(), text.concat()))
    };
    let mut wrong = Vec::new();
    let forget = || {
        let _ = std::fs::remove_dir_all(ws.join(".lake"));
    };
    let no_pack: &[(&str, &str)] = &[sysroot, ("SLEAN_PACK", "0")];
    // Who fills the cache, or leaves it as the one before did, and who then builds from it.
    for (side, filler, env) in [
        ("packs", Some((stock.as_path(), &[][..])), &no_pack[..1]),
        ("no-packs, after both of them", None, no_pack),
        ("no-packs", Some((lake, no_pack)), no_pack),
    ] {
        if filler.is_some() {
            let _ = std::fs::remove_dir_all(&cache);
        }
        // (the other build's files are there too)
        for add in [2, 1] {
            let base = format!(
                "module\n@[expose] public section\n@[noinline] def value (n : Nat) : Nat := n + {add}\n"
            );
            write(&ws.join("P/Base.lean"), &base)?;
            let Some((lake, env)) = filler else { continue };
            let (built, said) = build(lake, "P", env)?;
            if !built {
                wrong.push(format!("{side}, the library: {said}"));
            }
        }
        // Where the library was built, and in a directory with nothing but the sources.
        for place in ["there", "elsewhere"] {
            let (yes, said) = build(lake, "True", env)?;
            if !yes {
                wrong.push(format!("{side}, {place}: the true claim: {said}"));
            }
            let (no, said) = build(lake, "False", env)?;
            if no || !said.contains("is false") {
                wrong.push(format!("{side}, {place}: the false claim: {said}"));
            }
            forget();
        }
        // Each file there with the contents of another.
        for ext in [".ir", ".ir.sig"] {
            let files = artifacts(&cache, ext);
            let read = |f: &PathBuf| std::fs::read(f).map_err(|e| format!("{}: {e}", f.display()));
            let its = files.iter().map(read).collect::<Result<Vec<_>, _>>()?;
            let put = |by: usize| {
                let mut all = files.iter().enumerate();
                all.try_for_each(|(i, f)| {
                    let _ = std::fs::remove_file(f);
                    let bytes = &its[(i + by) % its.len()];
                    std::fs::write(f, bytes).map_err(|e| format!("{}: {e}", f.display()))
                })
            };
            put(1)?;
            for claim in ["True", "False"] {
                let (built, said) = build(lake, claim, env)?;
                if built || !said.contains("not what Lake put there") {
                    wrong.push(format!("{side}, another's {ext} files: {claim}: {said}"));
                }
            }
            put(0)?;
            forget();
        }
    }
    Ok(wrong)
}
