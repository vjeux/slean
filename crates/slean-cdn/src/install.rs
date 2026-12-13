//! Putting a fetched object to use in a Lake workspace (spec 037 FR4, DEC-4, DEC-5, FR8): the
//! workspace's packages by Lake's names, the revisions it pins, and the install of an object's
//! modules and Lake files into its packages' build directories, never overwriting a file, so that
//! `lake build` replays what the object holds. `xtask cdn get` and lake's own use share it.

use crate::{Entry, PackageRev};
use std::path::{Path, PathBuf};

/// The environment variable that turns fetching on (FR4): `1` for the official CDN repository
/// ([`OFFICIAL_REPO`]), or a channel release's download URL (`https://...` or `file://...`, a
/// mirror). Unset, empty or `0`, slean fetches nothing: opt-in until vjeux says otherwise.
pub const ENV: &str = "SLEAN_CDN";

/// The CDN repository on GitHub (live since Dec 13 2026), whose releases are the channels.
pub const OFFICIAL_REPO: &str = "vjeux/slean-cdn";

/// The download URL of `channel`'s release on the official repository.
pub fn official_base_url(channel: &crate::Channel) -> String {
    format!(
        "https://github.com/{OFFICIAL_REPO}/releases/download/{}",
        channel.tag()
    )
}

/// Where to fetch `channel`'s objects from, as [`ENV`] says: `None` when fetching is off.
pub fn base_url(channel: &crate::Channel) -> Option<String> {
    base_url_for(std::env::var(ENV).ok().as_deref(), channel)
}

fn base_url_for(value: Option<&str>, channel: &crate::Channel) -> Option<String> {
    match value.map(str::trim) {
        None | Some("" | "0") => None,
        Some("1") => Some(official_base_url(channel)),
        Some(url) => Some(url.trim_end_matches('/').to_string()),
    }
}

/// The raw value of [`ENV`], if set (prefer [`base_url`], which reads `1` and `0`).
pub fn base_url_from_env() -> Option<String> {
    std::env::var(ENV).ok().filter(|v| !v.trim().is_empty())
}

/// The package a lakefile declares, for a workspace Lake has not resolved yet: `name = "..."` in
/// `lakefile.toml`, else the first `package <name>` (`«name»`) of `lakefile.lean`.
fn lakefile_name(ws: &Path) -> Option<String> {
    if let Ok(t) = std::fs::read_to_string(ws.join("lakefile.toml")) {
        for l in t.lines() {
            if let Some(v) = l.trim().strip_prefix("name")
                && let Some(v) = v.trim_start().strip_prefix('=')
            {
                return Some(v.trim().trim_matches('"').to_string());
            }
        }
    }
    let t = std::fs::read_to_string(ws.join("lakefile.lean")).ok()?;
    t.lines().find_map(|l| {
        let rest = l.trim_start().strip_prefix("package ")?;
        let name = rest.split_whitespace().next()?;
        Some(
            name.trim_start_matches('«')
                .trim_end_matches('»')
                .to_string(),
        )
    })
}

fn manifest(ws: &Path) -> Option<serde_json::Value> {
    std::fs::read_to_string(ws.join("lake-manifest.json"))
        .ok()
        .and_then(|t| serde_json::from_str(&t).ok())
}

/// A Lake workspace's packages by Lake's names (DEC-4: `lake-manifest.json`'s `name` and each
/// dependency's, in `.lake/packages/<name>` or, for a path dependency, its `dir`), with their
/// build directories, the workspace's own first. Without a manifest, the lakefile's name and
/// the directories under `.lake/packages`; the workspace's directory name last of all.
pub fn packages(ws: &Path) -> Result<Vec<(String, PathBuf)>, String> {
    let ws = ws
        .canonicalize()
        .map_err(|e| format!("{}: {e}", ws.display()))?;
    let dir_name = ws
        .file_name()
        .map(|n| n.to_string_lossy().to_string())
        .ok_or("a workspace is a directory")?;
    let m = manifest(&ws);
    let root = m
        .as_ref()
        .and_then(|m| m["name"].as_str())
        .map(str::to_string)
        .or_else(|| lakefile_name(&ws))
        .unwrap_or(dir_name);
    let mut out = vec![(root, ws.join(".lake/build"))];
    match m.as_ref().and_then(|m| m["packages"].as_array()) {
        Some(deps) => {
            for d in deps {
                let Some(name) = d["name"].as_str() else {
                    continue;
                };
                let dir = match d["dir"].as_str() {
                    Some(dir) if d["type"] == "path" => ws.join(dir),
                    _ => ws.join(".lake/packages").join(name),
                };
                out.push((name.to_string(), dir.join(".lake/build")));
            }
        }
        None => {
            let deps = ws.join(".lake/packages");
            let mut names: Vec<String> = std::fs::read_dir(&deps)
                .into_iter()
                .flatten()
                .flatten()
                .map(|e| e.file_name().to_string_lossy().to_string())
                .collect();
            names.sort();
            for n in names {
                let b = deps.join(&n).join(".lake/build");
                out.push((n, b));
            }
        }
    }
    Ok(out)
}

/// The packages a workspace pins (DEC-5): each of `lake-manifest.json`'s packages at its `rev`.
pub fn pins(ws: &Path) -> Result<Vec<PackageRev>, String> {
    let m = manifest(ws).ok_or_else(|| format!("{}: no lake-manifest.json", ws.display()))?;
    Ok(m["packages"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(|p| {
            Some(PackageRev {
                name: p["name"].as_str()?.into(),
                rev: p["rev"].as_str()?.into(),
            })
        })
        .collect())
}

/// The directory of `object`'s hydrated modules, under `cache` by its content id, made once:
/// decoded (over `over`, the store a delta names, FR8), written under a temporary name, then
/// renamed into place. The object's content id is checked against `entry`'s.
pub fn hydrated(
    object: &Path,
    entry: &Entry,
    over: Option<&Path>,
    cache: &Path,
) -> Result<PathBuf, String> {
    let dir = cache.join("hydrated").join(&entry.content_id);
    let marker = dir.join(".slean-hydrated");
    if marker.is_file() {
        return Ok(dir);
    }
    let at = |p: &Path, e: &dyn std::fmt::Display| format!("{}: {e}", p.display());
    let enc = slean_db::values::of_path(object)
        .map_err(|e| at(object, &e))?
        .ok_or_else(|| at(object, &"no value store"))?;
    if enc.content_id() != entry.content_id {
        return Err(at(
            object,
            &"not the content id its index entry names (FR1)",
        ));
    }
    let dec = match enc.base {
        None => slean_db::values::decode(&enc).map_err(|e| at(object, &e))?,
        Some(b) => {
            let base =
                over.ok_or_else(|| at(object, &"a delta store, and no base store given (FR8)"))?;
            let benc = slean_db::values::of_path(base)
                .map_err(|e| at(base, &e))?
                .ok_or_else(|| at(base, &"no value store"))?;
            if benc.content_id_bytes() != b.id {
                return Err(at(base, &"not the base this delta store names (FR8)"));
            }
            let bdec = slean_db::values::decode(&benc).map_err(|e| at(base, &e))?;
            drop(benc);
            slean_db::values::Decoder::with_base(&enc, bdec, b.id)
                .and_then(|d| d.finish())
                .map_err(|e| at(object, &e))?
        }
    };
    drop(enc);
    std::fs::create_dir_all(cache.join("hydrated")).map_err(|e| at(cache, &e))?;
    let tmp = dir.with_extension(format!("tmp.{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    dec.hydrate(&tmp).map_err(|e| at(&tmp, &e))?;
    std::fs::write(tmp.join(".slean-hydrated"), b"").map_err(|e| at(&tmp, &e))?;
    if std::fs::rename(&tmp, &dir).is_err() {
        let _ = std::fs::remove_dir_all(&tmp);
        if !marker.is_file() {
            return Err(at(&dir, &"could not be put in place"));
        }
    }
    Ok(dir)
}

/// What [`install`] did.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Installed {
    /// Modules whose Lake files the object brought.
    pub modules: usize,
    pub written: usize,
    /// Files already there, kept.
    pub kept: usize,
}

/// The regions a store holds of a module, beside its trace in `lib/lean`.
const REGIONS: [&str; 5] = ["olean", "olean.server", "olean.private", "ir", "ir.sig"];

/// Installs `object` (fetched for `entry`; a delta over `over`, FR8) and its Lake files
/// (`<package>/lib/lean/...`, `<package>/ir/...`, DEC-4) into `packages` (from [`packages`]): each
/// module whose trace the Lake files hold gets its hydrated regions beside it in its package's
/// `lib/lean`, and every file goes where Lake wrote it, a file already there kept (a local build
/// wins). Then `lake build` replays them.
pub fn install(
    object: &Path,
    entry: &Entry,
    lake_files: &Path,
    over: Option<&Path>,
    packages: &[(String, PathBuf)],
) -> Result<Installed, String> {
    let dir = hydrated(object, entry, over, &crate::default_cache())?;
    let build_of =
        |pkg: &str| -> Option<&PathBuf> { packages.iter().find(|(n, _)| n == pkg).map(|(_, b)| b) };
    let f =
        std::fs::File::open(lake_files).map_err(|e| format!("{}: {e}", lake_files.display()))?;
    let z = ruzstd::decoding::StreamingDecoder::new(std::io::BufReader::with_capacity(1 << 20, f))
        .map_err(|e| format!("{}: {e}", lake_files.display()))?;
    let mut archive = tar::Archive::new(std::io::BufReader::with_capacity(1 << 20, z));
    let mut done = Installed::default();
    let err = |p: &Path, e: &dyn std::fmt::Display| format!("{}: {e}", p.display());
    for e in archive.entries().map_err(|e| err(lake_files, &e))? {
        let mut e = e.map_err(|e| err(lake_files, &e))?;
        if !e.header().entry_type().is_file() {
            continue;
        }
        let path = e.path().map_err(|e| err(lake_files, &e))?.into_owned();
        if !path
            .components()
            .all(|c| matches!(c, std::path::Component::Normal(_)))
        {
            return Err(format!("{}: not a plain path (DEC-4)", path.display()));
        }
        let s = path.to_string_lossy().to_string();
        let Some((pkg, rel)) = s.split_once('/') else {
            return Err(format!("{s}: not <package>/... (DEC-4)"));
        };
        // A package the workspace does not have: nothing of it is installed.
        let Some(build) = build_of(pkg) else {
            continue;
        };
        let dst = build.join(rel);
        if let Some(parent) = dst.parent() {
            std::fs::create_dir_all(parent).map_err(|e| err(parent, &e))?;
        }
        // A module's trace names its module: its hydrated regions go beside it.
        if let Some(stem) = rel
            .strip_prefix("lib/lean/")
            .and_then(|r| r.strip_suffix(".trace"))
        {
            done.modules += 1;
            for ext in REGIONS {
                let src = dir.join(format!("{stem}.{ext}"));
                if !src.is_file() {
                    continue;
                }
                let to = build.join(format!("lib/lean/{stem}.{ext}"));
                if to.exists() {
                    done.kept += 1;
                    continue;
                }
                std::fs::copy(&src, &to).map_err(|e| err(&to, &e))?;
                done.written += 1;
            }
        }
        if dst.exists() {
            done.kept += 1;
            continue;
        }
        e.unpack(&dst).map_err(|e| err(&dst, &e))?;
        done.written += 1;
    }
    Ok(done)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 037 FR4: fetching is opt-in: `SLEAN_CDN` unset, empty or `0` is off, `1` is the official
    /// repository's channel release, anything else a channel release's URL (a mirror).
    #[test]
    fn fetching_is_opt_in() {
        let ch = crate::Channel {
            lean_version: "4.36.0".into(),
            lean_githash: "0".repeat(40),
            format: 6,
            layout: 2,
        };
        for off in [None, Some(""), Some("0"), Some(" ")] {
            assert_eq!(base_url_for(off, &ch), None, "{off:?}");
        }
        assert_eq!(
            base_url_for(Some("1"), &ch).as_deref(),
            Some("https://github.com/vjeux/slean-cdn/releases/download/v4.36.0-f6.2")
        );
        assert_eq!(
            base_url_for(Some("file:///srv/mirror/v4.36.0-f6.2/"), &ch).as_deref(),
            Some("file:///srv/mirror/v4.36.0-f6.2")
        );
    }

    /// spec 037 DEC-4, DEC-5: a workspace's packages are Lake's names (the manifest's, else the
    /// lakefile's), path dependencies at their `dir`; its pins are the manifest's revisions.
    #[test]
    fn packages_are_named_as_lake_names_them() {
        let d = std::env::temp_dir().join(format!("slean-cdn-ws-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let ws = d.join("checkout-dir");
        std::fs::create_dir_all(&ws).unwrap();
        std::fs::write(
            ws.join("lakefile.lean"),
            "import Lake\npackage «e2e» where\n",
        )
        .unwrap();
        let p = packages(&ws).unwrap();
        assert_eq!(p[0].0, "e2e", "the lakefile's name, not the directory's");
        std::fs::write(
            ws.join("lake-manifest.json"),
            r#"{"name": "root", "packages": [
                {"name": "mathlib", "type": "git", "rev": "abc"},
                {"name": "local", "type": "path", "dir": "../local", "rev": "def"}]}"#,
        )
        .unwrap();
        let p = packages(&ws).unwrap();
        let ws = ws.canonicalize().unwrap();
        assert_eq!(
            p,
            [
                ("root".to_string(), ws.join(".lake/build")),
                (
                    "mathlib".to_string(),
                    ws.join(".lake/packages/mathlib/.lake/build")
                ),
                ("local".to_string(), ws.join("../local/.lake/build")),
            ]
        );
        assert_eq!(
            pins(&ws).unwrap(),
            [
                PackageRev {
                    name: "mathlib".into(),
                    rev: "abc".into()
                },
                PackageRev {
                    name: "local".into(),
                    rev: "def".into()
                }
            ]
        );
        let _ = std::fs::remove_dir_all(d);
    }
}
