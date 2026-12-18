//! Putting a fetched object to use in a Lake workspace (spec 035 FR16, DEC-13, DEC-14, FR20): the
//! workspace's packages by Lake's names, the revisions it pins, and the install of an object's
//! modules and Lake files into its packages' build directories, never overwriting a file, so that
//! `lake build` replays what the object holds. `xtask cdn get` and lake's own use share it.

use crate::cdn::{Entry, PackageRev};
use std::io::Read as _;
use std::path::{Path, PathBuf};

/// The environment variable that turns fetching on (FR4): `1` for the official CDN repository
/// ([`OFFICIAL_REPO`]), or a channel release's download URL (`https://...` or `file://...`, a
/// mirror). Unset, empty or `0`, slean fetches nothing: opt-in until vjeux says otherwise.
pub const ENV: &str = "SLEAN_CDN";

/// The CDN repository on GitHub (live since Dec 13 2026), whose releases are the channels.
pub const OFFICIAL_REPO: &str = crate::cdn::CDN_REPO;

/// The download URL of `channel`'s release on the official repository.
pub fn official_base_url(channel: &crate::cdn::Channel) -> String {
    format!(
        "https://github.com/{OFFICIAL_REPO}/releases/download/{}",
        channel.tag()
    )
}

/// Where to fetch `channel`'s objects from, as [`ENV`] says (spec 035 FR16, on by default): the
/// official repository's channel release when unset, empty or `1`; `None` (off) for `0`, `off` or
/// `false`; any other value is a channel release's URL.
pub fn base_url(channel: &crate::cdn::Channel) -> Option<String> {
    base_url_for(std::env::var(ENV).ok().as_deref(), channel)
}

fn base_url_for(value: Option<&str>, channel: &crate::cdn::Channel) -> Option<String> {
    match value.map(str::trim) {
        None | Some("" | "1") => Some(official_base_url(channel)),
        Some(v)
            if ["0", "off", "false"]
                .iter()
                .any(|o| v.eq_ignore_ascii_case(o)) =>
        {
            None
        }
        Some(url) => Some(url.trim_end_matches('/').to_string()),
    }
}

/// The raw value of [`ENV`], if set (prefer [`base_url`], which reads its default and its off values).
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

/// The directory of `object`'s modules as `.olean` files (`<module path>.<part>`), under `cache`
/// by its content id, made once (FR16 with `SLEAN_OLEAN=1`: what stock Lake replays): the pack
/// decoded in memory (the compact object in the cache stays as it is), its modules' files written
/// back by the stock adapter, under a temporary name, then renamed into place. The pack's content
/// id is checked against `entry`'s.
pub fn hydrated(object: &Path, entry: &Entry, cache: &Path) -> Result<PathBuf, String> {
    let dir = cache.join("hydrated").join(&entry.content_id);
    let marker = dir.join(".slean-hydrated");
    if marker.is_file() {
        return Ok(dir);
    }
    let at = |p: &Path, e: &dyn std::fmt::Display| format!("{}: {e}", p.display());
    let bytes = std::fs::read(object).map_err(|e| at(object, &e))?;
    let raw = if crate::compact::is_compact(&bytes) {
        crate::compact::decode_owned(bytes).map_err(|e| at(object, &e))?
    } else {
        bytes
    };
    let pack = crate::raw::Pack::open(std::sync::Arc::new(raw)).map_err(|e| at(object, &e))?;
    if hex(&pack.content_id[..16]) != entry.content_id {
        return Err(at(object, &"not the content id its index entry names"));
    }
    let names = crate::adapter::module_names(&pack).map_err(|e| at(object, &e))?;
    let files = crate::adapter::module_files(&pack).map_err(|e| at(object, &e))?;
    drop(pack);
    std::fs::create_dir_all(cache.join("hydrated")).map_err(|e| at(cache, &e))?;
    let tmp = dir.with_extension(format!("tmp.{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    for (info, b) in files {
        let (Some(name), Some(suffix)) = (
            names.get(info.module as usize),
            crate::adapter::part_suffix(info.level),
        ) else {
            continue;
        };
        let file = tmp.join(format!("{}{suffix}", name.replace('.', "/")));
        if let Some(parent) = file.parent() {
            std::fs::create_dir_all(parent).map_err(|e| at(parent, &e))?;
        }
        std::fs::write(&file, b).map_err(|e| at(&file, &e))?;
    }
    std::fs::create_dir_all(&tmp).map_err(|e| at(&tmp, &e))?;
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
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Installed {
    /// Modules whose Lake files the object brought.
    pub modules: usize,
    pub written: usize,
    /// Files already there, kept.
    pub kept: usize,
    /// With [`Mode::Pack`], where the object now is: a package's `lib/lean/cdn.package.slean`.
    pub pack: Option<PathBuf>,
}

/// How [`install`] puts an object's modules in place (spec 035 FR22, spec 017 FR45).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    /// Each module's `.olean` files written back beside its trace, for a build that reads them
    /// (stock Lake, `SLEAN_OLEAN=1`).
    Hydrate,
    /// The object, a compact package pack, as a package pack of every package it holds modules
    /// of, `<lib dir>/cdn.package.slean` ([`PACK_FILE`]), raw: made raw once (spec 017 FR52), the
    /// other packages' files links to it; `lean` finds the modules there by name (spec 017 FR54),
    /// nothing hydrated.
    Pack,
}

/// spec 035 FR22: the file an object is in a package's `lib/lean`.
pub const PACK_FILE: &str = "cdn.package.slean";

/// spec 017 FR45: the mode a fetch installs in unless its caller says otherwise: [`Mode::Pack`] when
/// Lake builds natively (the default), else [`Mode::Hydrate`] (`SLEAN_OLEAN=1`: slean-lake's native
/// rule, without its check that the toolchain writes `.slean` files).
pub fn mode_from_env() -> Mode {
    mode_in(std::env::var_os("SLEAN_OLEAN").as_deref())
}

/// [`mode_from_env`] with `SLEAN_OLEAN`'s value.
fn mode_in(olean: Option<&std::ffi::OsStr>) -> Mode {
    if olean.is_some_and(|v| v == "1") {
        Mode::Hydrate
    } else {
        Mode::Pack
    }
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

/// The packages an object is installed into (spec 017 FR45): every package of the workspace's,
/// past its own, that the entry's pins name, else the workspace's own; the first is where the
/// object is installed, the others link to it.
fn holders<'a>(entry: &Entry, packages: &'a [(String, PathBuf)]) -> Vec<&'a PathBuf> {
    let pins: std::collections::HashSet<&str> =
        entry.packages.iter().map(|p| p.name.as_str()).collect();
    let mut holders: Vec<&PathBuf> = packages
        .iter()
        .skip(1)
        .filter(|(n, _)| pins.contains(n.as_str()))
        .map(|(_, b)| b)
        .collect();
    if holders.is_empty() {
        holders.extend(packages.first().map(|(_, b)| b));
    }
    holders
}

/// spec 035 FR22: `object` (a compact package pack fetched for `entry`) as [`PACK_FILE`] in the
/// `lib/lean` of every package of [`holders`]: linked into the first under a temporary name,
/// renamed into place, made raw there (spec 017 FR52: in place, under its lock; the cache keeps the
/// compact object, which a rename over the link leaves as it is), its content id checked against
/// the entry's, then linked into the others. The pack's path in the first.
fn place_pack(
    object: &Path,
    entry: &Entry,
    packages: &[(String, PathBuf)],
) -> Result<PathBuf, String> {
    let holders = holders(entry, packages);
    let primary = holders.first().ok_or("a workspace with no package")?;
    let err = |p: &Path, e: &dyn std::fmt::Display| format!("{}: {e}", p.display());
    let place = |build: &Path, from: &Path| -> Result<PathBuf, String> {
        let lib = build.join("lib/lean");
        std::fs::create_dir_all(&lib).map_err(|e| err(&lib, &e))?;
        let dst = lib.join(PACK_FILE);
        let tmp = lib.join(format!(".{PACK_FILE}.{}.tmp", std::process::id()));
        let _ = std::fs::remove_file(&tmp);
        if std::fs::hard_link(from, &tmp).is_err() {
            std::fs::copy(from, &tmp).map_err(|e| err(&tmp, &e))?;
        }
        std::fs::rename(&tmp, &dst).map_err(|e| err(&dst, &e))?;
        Ok(dst)
    };
    let dst = place(primary, object)?;
    let raw = crate::install::raw_path_in(&dst, None).map_err(|e| err(&dst, &e))?;
    let mut head = [0u8; crate::format::HEADER_LEN];
    std::fs::File::open(&raw)
        .and_then(|mut f| f.read_exact(&mut head))
        .map_err(|e| err(&raw, &e))?;
    if hex(&head[48..64]) != entry.content_id {
        let _ = std::fs::remove_file(&raw);
        return Err(format!(
            "{}: the pack is {}, the index names {}",
            entry.project,
            hex(&head[48..64]),
            entry.content_id
        ));
    }
    for build in &holders[1..] {
        place(build, &raw)?;
    }
    Ok(raw)
}

/// The parts a module's `.olean` files hold, beside its trace in `lib/lean`.
const REGIONS: [&str; 5] = ["olean", "olean.server", "olean.private", "ir", "ir.sig"];

/// Installs `object` (fetched for `entry`) and its Lake files (`<package>/lib/lean/...`,
/// `<package>/ir/...`, DEC-4) into `packages` (from [`packages`]), every Lake file where Lake wrote
/// it, a file already there kept (a local build wins). With [`Mode::Pack`] the object becomes the
/// package pack of the packages it holds modules of ([`place_pack`]) and nothing is decoded; with
/// [`Mode::Hydrate`], each module whose trace the Lake files hold gets its `.olean` files beside it
/// in its package's `lib/lean`. Then `lake build` replays them.
pub fn install(
    object: &Path,
    entry: &Entry,
    lake_files: &Path,
    packages: &[(String, PathBuf)],
    mode: Mode,
) -> Result<Installed, String> {
    let (pack, dir) = match mode {
        Mode::Hydrate => (
            None,
            Some(hydrated(object, entry, &crate::cdn::default_cache())?),
        ),
        Mode::Pack => (Some(place_pack(object, entry, packages)?), None),
    };
    let mut done = unpack_lake_files(lake_files, packages, dir.as_deref())?;
    done.pack = pack;
    Ok(done)
}

/// spec 035 FR21: fetches `entry`'s object and Lake files with `fetcher` and installs them as
/// [`install`] does, overlapping the work: both downloads run at once, and with [`Mode::Pack`] the
/// Lake files are unpacked while the pack is made raw. Nothing is installed before both downloads
/// are verified (a trace without its module would claim it built), and everything is done when it
/// returns.
pub fn fetch_install(
    fetcher: &crate::cdn::Fetcher,
    entry: &Entry,
    packages: &[(String, PathBuf)],
    mode: Mode,
) -> Result<Installed, String> {
    let (object, lake) = fetch_both(fetcher, entry)?;
    if mode == Mode::Hydrate {
        return install(&object, entry, &lake, packages, mode);
    }
    std::thread::scope(|s| {
        let unpacked = s.spawn(|| unpack_lake_files(&lake, packages, None));
        let placed = place_pack(&object, entry, packages);
        let mut done = unpacked
            .join()
            .map_err(|_| format!("{}: installing the Lake files failed", entry.project))??;
        done.pack = Some(placed?);
        Ok(done)
    })
}

/// spec 035 FR21: `entry`'s object and its Lake files in the cache, verified, downloaded at once
/// (each reused when a verified copy is there, as [`crate::cdn::Fetcher::fetch`] does).
pub fn fetch_both(
    fetcher: &crate::cdn::Fetcher,
    entry: &Entry,
) -> Result<(PathBuf, PathBuf), String> {
    std::thread::scope(|s| {
        let lake = s.spawn(|| {
            fetcher
                .fetch_lake_files(entry)?
                .ok_or_else(|| format!("{}: no Lake files in the index", entry.project))
        });
        let object = fetcher.fetch(entry);
        let lake = lake
            .join()
            .map_err(|_| format!("{}: fetching the Lake files failed", entry.project))?;
        Ok((object?, lake?))
    })
}

/// [`install`]'s Lake files, unpacked into `packages`, each where Lake wrote it, a file already
/// there kept; with `dir` (a [`Mode::Hydrate`] install's `.olean` files, [`hydrated`]), each
/// module's files beside its trace.
fn unpack_lake_files(
    lake_files: &Path,
    packages: &[(String, PathBuf)],
    dir: Option<&Path>,
) -> Result<Installed, String> {
    let mut done = Installed::default();
    let build_of =
        |pkg: &str| -> Option<&PathBuf> { packages.iter().find(|(n, _)| n == pkg).map(|(_, b)| b) };
    let f =
        std::fs::File::open(lake_files).map_err(|e| format!("{}: {e}", lake_files.display()))?;
    let mut z =
        zstd::stream::read::Decoder::with_buffer(std::io::BufReader::with_capacity(1 << 20, f))
            .map_err(|e| format!("{}: {e}", lake_files.display()))?;
    // Any window `zstd --long` writes.
    z.window_log_max(31)
        .map_err(|e| format!("{}: {e}", lake_files.display()))?;
    let mut archive = tar::Archive::new(std::io::BufReader::with_capacity(1 << 20, z));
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
            return Err(format!("{}: not a plain path", path.display()));
        }
        let s = path.to_string_lossy().to_string();
        let Some((pkg, rel)) = s.split_once('/') else {
            return Err(format!("{s}: not <package>/..."));
        };
        // A package the workspace does not have: nothing of it is installed.
        let Some(build) = build_of(pkg) else {
            continue;
        };
        let dst = build.join(rel);
        if let Some(parent) = dst.parent() {
            std::fs::create_dir_all(parent).map_err(|e| err(parent, &e))?;
        }
        // A module's trace names its module: its `.olean` files go beside it (Hydrate).
        if let Some(stem) = rel
            .strip_prefix("lib/lean/")
            .and_then(|r| r.strip_suffix(".trace"))
        {
            done.modules += 1;
            if let Some(dir) = dir {
                for ext in &REGIONS[..] {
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

    /// spec 017 FR45: a fetch installs a package pack unless `SLEAN_OLEAN=1` (perf-daemon:
    /// slean-lake's rule; the old opt-in variable is gone).
    #[test]
    fn install_mode_follows_native_slean() {
        use std::ffi::OsStr;
        assert_eq!(mode_in(None), Mode::Pack);
        assert_eq!(mode_in(Some(OsStr::new("1"))), Mode::Hydrate);
        assert_eq!(mode_in(Some(OsStr::new("0"))), Mode::Pack);
    }

    /// A compact package pack (no modules) and its content id, standing for an object.
    fn compact_object() -> (Vec<u8>, String) {
        use crate::format::{Profile, Ref, value_kind};
        let mut v = crate::tables::ValueTable::default();
        let a = v.intern(value_kind::CTOR, 0, &[Ref::Scalar(1), Ref::Scalar(2)], &[]);
        v.intern(value_kind::ARRAY, 0, &[Ref::Value(a)], &[3; 9]);
        let sections: Vec<crate::write::Section> =
            crate::write::value_sections(&v).into_iter().collect();
        let raw = crate::write::to_bytes(Profile::Package, "lean v4.36.0", &sections).0;
        let id = hex(&raw[48..64]);
        let pack = crate::raw::Pack::open(std::sync::Arc::new(raw)).unwrap();
        (crate::compact::encode(&pack, 3).unwrap(), id)
    }

    /// Lake files holding `dep`'s module `Dep`: its trace and `.ilean`.
    fn lake_files(d: &Path) -> PathBuf {
        let mut tar = tar::Builder::new(Vec::new());
        for (path, bytes) in [
            ("dep/lib/lean/Dep.trace", &b"{}"[..]),
            ("dep/lib/lean/Dep.ilean", b"i"),
        ] {
            let mut h = tar::Header::new_gnu();
            h.set_size(bytes.len() as u64);
            h.set_mode(0o644);
            h.set_cksum();
            tar.append_data(&mut h, path, bytes).unwrap();
        }
        let lake = d.join("lake.tar.zst");
        std::fs::write(
            &lake,
            zstd::encode_all(&tar.into_inner().unwrap()[..], 1).unwrap(),
        )
        .unwrap();
        lake
    }

    /// spec 035 FR22, spec 017 FR45: with [`Mode::Pack`], an object becomes the package pack of
    /// every dependency it pins, `lib/lean/cdn.package.slean`, made raw in the first and linked
    /// into the others (the cache's compact copy kept as it is), its Lake files go where Lake wrote
    /// them, and nothing is hydrated; an object that is not the content id its entry names is
    /// refused.
    #[test]
    fn objects_install_as_a_package_pack_for_native_builds() {
        let d = std::env::temp_dir().join(format!("slean-cdn-pack-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let ws = d.join("ws");
        std::fs::create_dir_all(&ws).unwrap();
        std::fs::write(
            ws.join("lake-manifest.json"),
            r#"{"name": "root", "packages": [{"name": "dep", "type": "git", "rev": "abc"}, {"name": "dep2", "type": "git", "rev": "def"}, {"name": "other", "type": "git", "rev": "ghi"}]}"#,
        )
        .unwrap();
        let (compact, id) = compact_object();
        let object = d.join("object.slean");
        std::fs::write(&object, &compact).unwrap();
        let lake = lake_files(&d);
        let mut entry = Entry {
            project: "dep".into(),
            digest: String::new(),
            size: compact.len() as u64,
            content_id: id,
            roots: vec![],
            modules: vec!["Dep".into()],
            modules_asset: None,
            lake_files: None,
            packages: vec![
                PackageRev {
                    name: "dep".into(),
                    rev: "abc".into(),
                },
                PackageRev {
                    name: "dep2".into(),
                    rev: "def".into(),
                },
            ],
        };
        let packages = packages(&ws).unwrap();
        let done = install(&object, &entry, &lake, &packages, Mode::Pack).unwrap();
        let pkgs = ws.canonicalize().unwrap().join(".lake/packages");
        let lib = pkgs.join("dep/.lake/build/lib/lean");
        assert_eq!(done.pack.as_deref(), Some(lib.join(PACK_FILE).as_path()));
        let raw = std::fs::read(lib.join(PACK_FILE)).unwrap();
        assert!(crate::raw::is_pack(&raw) && !crate::compact::is_compact(&raw));
        assert_eq!(std::fs::read(&object).unwrap(), compact, "the cache's copy");
        assert_eq!(std::fs::read(lib.join("Dep.ilean")).unwrap(), b"i");
        assert!(lib.join("Dep.trace").is_file());
        assert!(!lib.join("Dep.olean").exists(), "nothing hydrated");
        assert_eq!((done.modules, done.written), (1, 2));
        // Every pinned package holds it too, so that `lake env lean` finds its modules by the
        // search path's per-directory rule; a package the object does not hold has none.
        let dep2 = pkgs.join("dep2/.lake/build/lib/lean").join(PACK_FILE);
        assert_eq!(std::fs::read(&dep2).unwrap(), raw);
        assert!(
            !pkgs
                .join("other/.lake/build/lib/lean")
                .join(PACK_FILE)
                .exists()
        );
        // Another content id than the entry's is refused.
        entry.content_id = "1".repeat(32);
        let e = install(&object, &entry, &lake, &packages, Mode::Pack).unwrap_err();
        assert!(e.contains("the index names"), "{e}");
        let _ = std::fs::remove_dir_all(d);
    }

    /// spec 035 FR21: a fetch and install downloads the object and its Lake files at once and
    /// installs both, the Lake files unpacked while the pack is made raw; nothing is installed
    /// when either download fails, so no trace claims a module whose pack is missing.
    #[test]
    fn fetch_install_overlaps_and_installs_nothing_half_fetched() {
        let d = std::env::temp_dir().join(format!("slean-cdn-fetchinst-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let (ws, release) = (d.join("ws"), d.join("release"));
        std::fs::create_dir_all(&ws).unwrap();
        std::fs::create_dir_all(&release).unwrap();
        std::fs::write(
            ws.join("lake-manifest.json"),
            r#"{"name": "root", "packages": [{"name": "dep", "type": "git", "rev": "abc"}]}"#,
        )
        .unwrap();
        let (compact, id) = compact_object();
        let object = d.join("object.slean");
        std::fs::write(&object, &compact).unwrap();
        let (size, digest) = crate::cdn::digest_file(&object).unwrap();
        let lake = lake_files(&d);
        let (lake_size, lake_digest) = crate::cdn::digest_file(&lake).unwrap();
        let mut entry = Entry {
            project: "dep".into(),
            digest,
            size,
            content_id: id,
            roots: vec![],
            modules: vec!["Dep".into()],
            modules_asset: None,
            lake_files: None,
            packages: vec![PackageRev {
                name: "dep".into(),
                rev: "abc".into(),
            }],
        };
        entry.lake_files = Some(crate::cdn::Asset {
            name: entry.lake_files_name(),
            size: lake_size,
            digest: lake_digest,
        });
        let fetcher = crate::cdn::Fetcher {
            base_url: format!("file://{}", release.display()),
            cache: d.join("cache"),
            curl: "curl".into(),
        };
        let packages = packages(&ws).unwrap();
        let lib = ws
            .canonicalize()
            .unwrap()
            .join(".lake/packages/dep/.lake/build/lib/lean");
        // Only the Lake files on the channel: nothing installed.
        std::fs::copy(&lake, release.join(entry.lake_files_name())).unwrap();
        assert!(fetch_install(&fetcher, &entry, &packages, Mode::Pack).is_err());
        assert!(!lib.join("Dep.trace").exists(), "a trace without its pack");
        assert!(!lib.join(PACK_FILE).exists());
        // Both: the pack placed and the Lake files unpacked.
        std::fs::copy(&object, release.join(entry.file_name())).unwrap();
        let done = fetch_install(&fetcher, &entry, &packages, Mode::Pack).unwrap();
        assert_eq!((done.modules, done.written), (1, 2));
        assert_eq!(done.pack.as_deref(), Some(lib.join(PACK_FILE).as_path()));
        assert!(crate::raw::is_pack(
            &std::fs::read(lib.join(PACK_FILE)).unwrap()
        ));
        assert_eq!(std::fs::read(lib.join("Dep.ilean")).unwrap(), b"i");
        assert!(lib.join("Dep.trace").is_file());
        let _ = std::fs::remove_dir_all(d);
    }

    /// spec 035 FR16: fetching is on by default: `SLEAN_CDN` unset, empty or `1` is the official
    /// repository's channel release, `0`, `off` or `false` (any case) is off, anything else a
    /// channel release's URL (a mirror).
    #[test]
    fn fetching_is_on_by_default_with_opt_out() {
        let ch = crate::cdn::Channel {
            lean_version: "4.36.0".into(),
            lean_githash: "0".repeat(40),
            revision: 1,
            pack: 2,
        };
        for off in [
            Some("0"),
            Some("off"),
            Some("false"),
            Some(" OFF "),
            Some("False"),
        ] {
            assert_eq!(base_url_for(off, &ch), None, "{off:?}");
        }
        for on in [None, Some(""), Some(" "), Some("1")] {
            assert_eq!(
                base_url_for(on, &ch).as_deref(),
                Some(
                    format!("https://github.com/{OFFICIAL_REPO}/releases/download/v4.36.0-pk2.1")
                        .as_str()
                ),
                "{on:?}"
            );
        }
        assert_eq!(
            base_url_for(Some("file:///srv/mirror/v4.36.0-pk2.1/"), &ch).as_deref(),
            Some("file:///srv/mirror/v4.36.0-pk2.1")
        );
    }

    /// spec 035 DEC-13, DEC-14: a workspace's packages are Lake's names (the manifest's, else the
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
