//! `cargo xtask cdn` (spec 037): publishes prebuilt `.slean` databases on the CDN repository's
//! GitHub Releases, one release per channel, with the channel's `index.json` (FR2, FR3, FR6).
//! Driven from our own machines through `gh`, as `xtask release` is (spec 035 DEC-1).

use crate::util::Args;
use slean_cdn::{Channel, Entry, Index, SCHEMA};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

pub const USAGE: &str =
    "  cdn publish --repo OWNER/REPO --object PROJECT=FILE [--object ...] [--dry-run]
      Publishes each .slean database FILE (`slean-db build --values`, then `pack`) as PROJECT
      (`lean`, `mathlib@v4.36.0`) on its channel's release of the CDN repository (spec 037):
      creates the release if it is missing (never the latest release), uploads the objects,
      named by their BLAKE3-256 digest, that it lacks, then the channel's index.json. Refuses to
      change the object a published project names. --lake-files attaches the project's Lake files
      (`cdn lake-files`) as `<digest>.lake.tar.zst` (spec 037 DEC-4). --dry-run prints the gh
      calls instead.
      --mirror DIR publishes to a local mirror, DIR/<channel tag>/, which a fetcher reads at
      file://DIR/<channel tag> (tests, and lake's use of the CDN, offline).
  cdn lake-files --workspace DIR --object FILE --out OUT
      Writes OUT, a tar.zst of the Lake files of FILE's modules in the built Lake workspace DIR:
      for each module, every file Lake wrote for it in its package's `.lake/build/lib/lean` and
      `.lake/build/ir` but the compacted regions the value store holds (spec 037 DEC-4), at
      `<package>/lib/lean/...` and `<package>/ir/...` (the workspace is its directory name).
  cdn build --workspace DIR --toolchain DIR --project PROJECT --out DIR [--over STORE]
      Builds PROJECT's object and Lake files from the Lake workspace DIR with the release
      toolchain DIR (spec 037 FR6): `lake build` there first, then the value store of every
      module the workspace's packages built (each a root) on its own, OUT/PROJECT.slean, or with
      --over, a delta over STORE (FR8: the toolchain's lib/lean/slean-core.slean), and their Lake files as OUT/PROJECT.lake.tar.zst; prints the `cdn
      publish` call that publishes both. Mathlib's needs ~40 GB of memory.
  cdn get --base URL [--project PROJECT] --workspace DIR [--over STORE]
      Fetches PROJECT's object and Lake files from the CDN release at URL (https or file), or,
      without --project, the object for the package revisions DIR's lake-manifest.json pins,
      checked (FR1, FR4), and puts them in the Lake workspace DIR without overwriting a file: each
      module's hydrated files and Lake files go to its package's `.lake/build` (DEC-4), so that
      `lake build` replays it. A delta store (FR8) decodes over STORE, the store it names (the
      toolchain's lib/lean/slean-core.slean). The reference for lake's own use of the CDN.
  cdn entry FILE --project PROJECT
      Prints FILE's index entry and channel as JSON.
";

/// The value store layout a channel names (spec 037 FR2): slean-db's own, so that a new layout is a
/// new channel.
const LAYOUT: u32 = slean_db::values::LAYOUT;

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let raw: Vec<String> = args.collect();
    let sub = raw.first().cloned().unwrap_or_default();
    let flags = [
        "repo",
        "object",
        "project",
        "lake-files",
        "workspace",
        "out",
        "toolchain",
        "base",
        "mirror",
        "over",
    ];
    let args = Args::parse(raw.into_iter().skip(1), &flags)?;
    args.check(&[&flags[..], &["dry-run"]].concat())?;
    match sub.as_str() {
        "publish" => publish(&args),
        "entry" => {
            let file = args
                .positional
                .first()
                .ok_or("cdn entry FILE --project P")?;
            let project = args.value("project").ok_or("--project")?;
            let (channel, entry) = entry_of(Path::new(file), project)?;
            let v = serde_json::json!({"channel": channel, "entry": entry});
            println!("{}", serde_json::to_string_pretty(&v).unwrap());
            Ok(())
        }
        "build" => build(&args),
        "get" => get(&args),
        "lake-files" => {
            let ws = PathBuf::from(args.value("workspace").ok_or("--workspace DIR")?);
            let file = PathBuf::from(args.value("object").ok_or("--object FILE")?);
            let out = PathBuf::from(args.value("out").ok_or("--out FILE")?);
            let (_, entry) = entry_of(&file, "")?;
            let files = lake_files(&ws, &entry.modules)?;
            write_lake_files(&files, &out)?;
            eprintln!(
                "cdn: {} Lake files of {} modules -> {}",
                files.len(),
                entry.modules.len(),
                out.display()
            );
            Ok(())
        }
        _ => Err(format!("cdn: publish, entry or lake-files\n\n{USAGE}")),
    }
}

/// A database file's channel and index entry (FR1, FR2): its digest and size, its value store's
/// content id, its modules (sorted), and the store it is a delta over (FR8). `path` is a store
/// file (`values::to_file`, what `cdn build` writes) or a whole database with a value store.
fn entry_of(path: &Path, project: &str) -> Result<(Channel, Entry), String> {
    let at = |e: &dyn std::fmt::Display| format!("{}: {e}", path.display());
    let bytes = std::fs::read(path).map_err(|e| at(&e))?;
    let header = slean_db::format::parse_header(&bytes).map_err(|e| at(&e))?;
    let enc = slean_db::values::of_file(&bytes)
        .map_err(|e| at(&e))?
        .ok_or_else(|| at(&"no value store (`cdn build` writes one; spec 037 FR1)"))?;
    drop(bytes);
    let mut modules: Vec<String> = slean_db::values::modules(&enc)
        .map_err(|e| at(&e))?
        .into_iter()
        .map(|m| m.name)
        .collect();
    modules.sort();
    modules.dedup();
    let channel = Channel {
        lean_version: header.lean_version,
        lean_githash: header.githash,
        format: slean_db::format::VERSION,
        layout: LAYOUT,
    };
    let (size, digest) = slean_cdn::digest_file(path)?;
    let hex = |b: &[u8]| b.iter().map(|x| format!("{x:02x}")).collect::<String>();
    let entry = Entry {
        project: project.to_string(),
        digest,
        size,
        content_id: enc.content_id(),
        roots: vec![],
        modules,
        modules_asset: None,
        lake_files: None,
        packages: vec![],
        base: enc.base.map(|b| hex(&b.id)),
    };
    Ok((channel, entry))
}

/// The packages a workspace pins (DEC-5): each of `lake-manifest.json`'s packages at its `rev`, and,
/// with `own`, the workspace's own package at its checkout's commit (a publisher's view).
fn pins_of(ws: &Path, own: bool) -> Result<Vec<slean_cdn::PackageRev>, String> {
    let text = std::fs::read_to_string(ws.join("lake-manifest.json"))
        .map_err(|e| format!("{}: {e}", ws.join("lake-manifest.json").display()))?;
    let m: serde_json::Value = serde_json::from_str(&text).map_err(|e| e.to_string())?;
    let mut pins = Vec::new();
    if own {
        let name = m["name"]
            .as_str()
            .map(str::to_string)
            .or_else(|| lakefile_name(ws))
            .ok_or("lake-manifest.json: no name")?;
        let rev = crate::release::git(ws, &["rev-parse", "HEAD"])?;
        pins.push(slean_cdn::PackageRev {
            name,
            rev: rev.trim().to_string(),
        });
    }
    for p in m["packages"].as_array().into_iter().flatten() {
        if let (Some(name), Some(rev)) = (p["name"].as_str(), p["rev"].as_str()) {
            pins.push(slean_cdn::PackageRev {
                name: name.into(),
                rev: rev.into(),
            });
        }
    }
    Ok(pins)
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

/// A Lake workspace's packages by Lake's names (`lake-manifest.json`: its own `name`, and each
/// dependency's, in `.lake/packages/<name>` or its `dir`), with their build directories, the
/// workspace's own first (spec 037 DEC-4). Without a manifest, the directory names.
fn packages(ws: &Path) -> Result<Vec<(String, PathBuf)>, String> {
    let ws = ws
        .canonicalize()
        .map_err(|e| format!("{}: {e}", ws.display()))?;
    let dir_name = ws
        .file_name()
        .map(|n| n.to_string_lossy().to_string())
        .ok_or("--workspace: a directory")?;
    let manifest: Option<serde_json::Value> =
        std::fs::read_to_string(ws.join("lake-manifest.json"))
            .ok()
            .and_then(|t| serde_json::from_str(&t).ok());
    let root = manifest
        .as_ref()
        .and_then(|m| m["name"].as_str())
        .map(str::to_string)
        .or_else(|| lakefile_name(&ws))
        .unwrap_or(dir_name);
    let mut out = vec![(root, ws.join(".lake/build"))];
    match manifest.as_ref().and_then(|m| m["packages"].as_array()) {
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
            if deps.is_dir() {
                for e in crate::release::sorted_entries(&deps)? {
                    let name = e.file_name().to_string_lossy().to_string();
                    out.push((name, e.path().join(".lake/build")));
                }
            }
        }
    }
    Ok(out)
}

/// The library directories of a Lake workspace's packages, the workspace's own first.
fn package_libs(ws: &Path) -> Result<Vec<PathBuf>, String> {
    let mut libs = vec![ws.join(".lake/build/lib/lean")];
    let deps = ws.join(".lake/packages");
    if deps.is_dir() {
        for e in crate::release::sorted_entries(&deps)? {
            libs.push(e.path().join(".lake/build/lib/lean"));
        }
    }
    Ok(libs.into_iter().filter(|l| l.is_dir()).collect())
}

/// `cdn build` (FR6): a project's object and Lake files, from its workspace built by the release
/// toolchain.
fn build(args: &Args) -> Result<(), String> {
    let ws = PathBuf::from(args.value("workspace").ok_or("--workspace DIR")?);
    let toolchain = PathBuf::from(args.value("toolchain").ok_or("--toolchain DIR")?);
    let project = args.value("project").ok_or("--project PROJECT")?;
    let out = PathBuf::from(args.value("out").ok_or("--out DIR")?);
    if !toolchain.join(crate::release::MANIFEST).is_file() {
        return Err(format!(
            "{}: not a release toolchain (no {}): objects are built with one (spec 037 FR6)",
            toolchain.display(),
            crate::release::MANIFEST
        ));
    }
    let t = std::time::Instant::now();
    let st = std::process::Command::new(toolchain.join("bin/lake"))
        .arg("build")
        .current_dir(&ws)
        .status()
        .map_err(|e| format!("lake build: {e}"))?;
    if !st.success() {
        return Err(format!("lake build in {}: {st}", ws.display()));
    }
    eprintln!(
        "cdn build: lake build in {:.0} s",
        t.elapsed().as_secs_f64()
    );
    let libs = package_libs(&ws)?;
    let mut roots = Vec::new();
    for lib in &libs {
        let mut files = Vec::new();
        crate::util::walk(lib, &mut files);
        for f in files {
            let rel = f.strip_prefix(lib).map_err(|e| e.to_string())?;
            if let Some(m) = rel.to_string_lossy().strip_suffix(".olean") {
                roots.push(slean_olean::closure::mod_name(&m.replace('/', ".")));
            }
        }
    }
    roots.sort();
    roots.dedup();
    let mut search = vec![toolchain.join("lib/lean")];
    search.extend(libs);
    let search = slean_olean::closure::SearchPath::new(search);
    let t = std::time::Instant::now();
    // The value store on its own (`values::to_file`: all a fetcher hydrates), or (`--over`, FR8)
    // a delta over a base store, the toolchain's Lean core: the base's modules in its order, then
    // the project's closure, whose modules the base has cost their table entries only.
    let enc = match args.value("over") {
        None => {
            let closure = slean_olean::closure::open_closure(&search, &roots)
                .map_err(|e| format!("{project}: {e}"))?;
            slean_db::values::encode(&closure).map_err(|e| format!("{project}: {e}"))?
        }
        Some(b) => {
            let base = slean_db::values::of_path(Path::new(b))
                .map_err(|e| format!("{b}: {e}"))?
                .ok_or_else(|| format!("{b}: no value store"))?;
            let names: Vec<_> = slean_db::values::modules(&base)
                .map_err(|e| format!("{b}: {e}"))?
                .iter()
                .map(|m| slean_olean::closure::mod_name(&m.name))
                .collect();
            let mut closure = slean_olean::closure::open_closure(&search, &names)
                .map_err(|e| format!("{b}: {e}"))?;
            if closure.iter().map(|m| &m.name).ne(names.iter()) {
                return Err(format!(
                    "{b}: its modules do not open in its order from this toolchain (spec 037 FR8)"
                ));
            }
            let base_len = closure.len();
            closure.extend(
                slean_olean::closure::open_closure(&search, &roots)
                    .map_err(|e| format!("{project}: {e}"))?,
            );
            slean_db::values::encode_delta(
                &base,
                base_len,
                &closure,
                None,
                slean_db::values::SEGMENT,
            )
            .map_err(|e| format!("{project}: {e}"))?
        }
    };
    let packed = slean_db::values::to_file(enc).map_err(|e| format!("{project}: {e}"))?;
    std::fs::create_dir_all(&out).map_err(|e| format!("{}: {e}", out.display()))?;
    let object = out.join(format!("{project}.slean"));
    std::fs::write(&object, &packed).map_err(|e| format!("{}: {e}", object.display()))?;
    eprintln!(
        "cdn build: {} roots, {} ({} MB) in {:.0} s",
        roots.len(),
        object.display(),
        packed.len() >> 20,
        t.elapsed().as_secs_f64()
    );
    drop(packed);
    let (_, entry) = entry_of(&object, project)?;
    let files = lake_files(&ws, &entry.modules)?;
    let lake = out.join(format!("{project}.lake.tar.zst"));
    write_lake_files(&files, &lake)?;
    // DEC-5: the revisions it was built from, which `cdn publish` records in its entry.
    let pins = pins_of(&ws, true)?;
    let sidecar = out.join(format!("{project}.slean.packages.json"));
    std::fs::write(&sidecar, serde_json::to_string_pretty(&pins).unwrap())
        .map_err(|e| format!("{}: {e}", sidecar.display()))?;
    eprintln!(
        "cdn build: {} Lake files -> {}",
        files.len(),
        lake.display()
    );
    println!(
        "cargo xtask cdn publish --repo OWNER/REPO --object {project}={} --lake-files {project}={}",
        object.display(),
        lake.display()
    );
    Ok(())
}

/// The directory of `object`'s hydrated modules (FR4), under the CDN cache by its content id, made
/// once: decoded (a delta over `over`, the store it names, FR8), written under a temporary name and
/// renamed into place.
fn hydrate_object(object: &Path, entry: &Entry, over: Option<&str>) -> Result<PathBuf, String> {
    let dir = slean_cdn::default_cache()
        .join("hydrated")
        .join(&entry.content_id);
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
            let base = over.ok_or_else(|| {
                at(
                    object,
                    &"a delta store: --over names its base (spec 037 FR8)",
                )
            })?;
            let base = Path::new(base);
            let benc = slean_db::values::of_path(base)
                .map_err(|e| at(base, &e))?
                .ok_or_else(|| at(base, &"no value store"))?;
            if benc.content_id_bytes() != b.id {
                return Err(at(
                    base,
                    &"not the base this delta store names (spec 037 FR8)",
                ));
            }
            let bdec = slean_db::values::decode(&benc).map_err(|e| at(base, &e))?;
            drop(benc);
            slean_db::values::Decoder::with_base(&enc, bdec, b.id)
                .and_then(|d| d.finish())
                .map_err(|e| at(object, &e))?
        }
    };
    drop(enc);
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

/// `cdn get` (FR4, DEC-4): a project's object and Lake files into a workspace.
fn get(args: &Args) -> Result<(), String> {
    let base = args.value("base").ok_or("--base URL")?;
    let ws = PathBuf::from(args.value("workspace").ok_or("--workspace DIR")?);
    let ws = ws
        .canonicalize()
        .map_err(|e| format!("{}: {e}", ws.display()))?;
    let packages = packages(&ws)?;
    let fetcher = slean_cdn::Fetcher::new(base);
    let known = slean_cdn::Known {
        formats: &[slean_db::format::VERSION],
        layouts: &[LAYOUT],
    };
    let index = fetcher.fetch_index(known)?;
    // By name, or (DEC-5) the object for the revisions the workspace's manifest pins.
    let entry = match args.value("project") {
        Some(p) => index
            .find(p)
            .ok_or_else(|| format!("{base}: no {p} in its index"))?,
        None => {
            let pins = pins_of(&ws, false)?;
            index.for_pins(&pins).ok_or_else(|| {
                format!("{base}: no object for the revisions {} pins", ws.display())
            })?
        }
    }
    .clone();
    let project = entry.project.as_str();
    let object = fetcher.fetch(&entry)?;
    let lake = fetcher
        .fetch_lake_files(&entry)?
        .ok_or_else(|| format!("{project}: no Lake files in the index"))?;
    let hydrated = hydrate_object(&object, &entry, args.value("over"))?;
    let build_of = |pkg: &str| {
        packages
            .iter()
            .find(|(n, _)| n == pkg)
            .map(|(_, b)| b.clone())
            .unwrap_or_else(|| ws.join(".lake/packages").join(pkg).join(".lake/build"))
    };
    let mut zstd = std::process::Command::new("zstd")
        .args(["-dc", "--no-progress"])
        .arg(&lake)
        .stdout(std::process::Stdio::piped())
        .spawn()
        .map_err(|e| format!("zstd: {e}"))?;
    let mut archive = tar::Archive::new(zstd.stdout.take().unwrap());
    let (mut written, mut kept, mut modules) = (0usize, 0usize, 0usize);
    for e in archive.entries().map_err(|e| e.to_string())? {
        let mut e = e.map_err(|e| e.to_string())?;
        let path = e.path().map_err(|e| e.to_string())?.into_owned();
        let s = path.to_string_lossy().to_string();
        let Some((pkg, rel)) = s.split_once('/') else {
            return Err(format!("{s}: not <package>/... (spec 037 DEC-4)"));
        };
        if !path
            .components()
            .all(|c| matches!(c, std::path::Component::Normal(_)))
        {
            return Err(format!("{s}: not a plain path"));
        }
        let dst = build_of(pkg).join(rel);
        std::fs::create_dir_all(dst.parent().unwrap()).map_err(|e| e.to_string())?;
        // A module's trace names its module: its hydrated regions go beside it.
        if let Some(stem) = rel
            .strip_prefix("lib/lean/")
            .and_then(|r| r.strip_suffix(".trace"))
        {
            modules += 1;
            for ext in ["olean", "olean.server", "olean.private", "ir", "ir.sig"] {
                let src = hydrated.join(format!("{stem}.{ext}"));
                let to = build_of(pkg).join(format!("lib/lean/{stem}.{ext}"));
                if !src.is_file() {
                    continue;
                }
                if to.exists() {
                    kept += 1;
                    continue;
                }
                std::fs::copy(&src, &to).map_err(|e| format!("{}: {e}", to.display()))?;
                written += 1;
            }
        }
        if dst.exists() {
            kept += 1;
            continue;
        }
        std::fs::create_dir_all(dst.parent().unwrap()).map_err(|e| e.to_string())?;
        e.unpack(&dst)
            .map_err(|err| format!("{}: {err}", dst.display()))?;
        written += 1;
    }
    let st = zstd.wait().map_err(|e| e.to_string())?;
    if !st.success() {
        return Err(format!("zstd -d: {st}"));
    }
    eprintln!(
        "cdn get: {project}: {modules} modules into {}: {written} files written, {kept} kept",
        ws.display()
    );
    Ok(())
}

/// The compacted regions of a module the value store holds (spec 018): a module's Lake files are
/// every other file Lake wrote for it (spec 037 DEC-4).
const STORE_EXTS: [&str; 5] = ["olean", "olean.server", "olean.private", "ir", "ir.sig"];

/// Native code Lake builds: never part of the Lake files (spec 037 DEC-4, spec 003 FR14).
const NATIVE: [&str; 6] = ["c.o", "c.o.export", "c.o.noexport", "o", "so", "dylib"];

/// The Lake files of `modules` in the built workspace `ws` (spec 037 DEC-4): (path in the archive,
/// file), sorted. A module is found in the package whose `lib/lean` holds its `.olean`; one that
/// no package holds (the toolchain's `Init`, `Lean`, ...) has none.
fn lake_files(ws: &Path, modules: &[String]) -> Result<Vec<(String, PathBuf)>, String> {
    let packages = packages(ws)?;
    let mut listings: std::collections::HashMap<PathBuf, Vec<String>> = Default::default();
    let mut out = Vec::new();
    for m in modules {
        let rel = m.replace('.', "/");
        let Some((pkg, build)) = packages
            .iter()
            .find(|(_, b)| b.join("lib/lean").join(format!("{rel}.olean")).is_file())
        else {
            continue;
        };
        let (dir, last) = rel.rsplit_once('/').unwrap_or(("", &rel));
        for sub in ["lib/lean", "ir"] {
            let d = build.join(sub).join(dir);
            if !listings.contains_key(&d) {
                let names = match std::fs::read_dir(&d) {
                    Ok(rd) => rd
                        .filter_map(|e| e.ok())
                        .filter(|e| e.file_type().is_ok_and(|t| t.is_file()))
                        .map(|e| e.file_name().to_string_lossy().to_string())
                        .collect(),
                    Err(_) => Vec::new(),
                };
                listings.insert(d.clone(), names);
            }
            let prefix = format!("{last}.");
            for name in &listings[&d] {
                let Some(ext) = name.strip_prefix(&prefix) else {
                    continue;
                };
                if sub == "lib/lean" && STORE_EXTS.contains(&ext) {
                    continue;
                }
                // Native code (a precompiled module's `.c.o.export`, its hash and trace) is never
                // shipped: Lake compiles it again from the `.c` (spec 003 FR14).
                if NATIVE
                    .iter()
                    .any(|n| ext == *n || ext.starts_with(&format!("{n}.")))
                {
                    continue;
                }
                let inner = if dir.is_empty() {
                    name.clone()
                } else {
                    format!("{dir}/{name}")
                };
                out.push((format!("{pkg}/{sub}/{inner}"), d.join(name)));
            }
        }
    }
    out.sort();
    Ok(out)
}

/// Writes `files` as a deterministic tar (sorted, mtime 0, mode 0644, owner 0) through `zstd -19`.
fn write_lake_files(files: &[(String, PathBuf)], out: &Path) -> Result<(), String> {
    use std::io::Write;
    let part = out.with_extension("part");
    let mut zstd = std::process::Command::new("zstd")
        .args(["-19", "-T0", "-q", "-f", "-o"])
        .arg(&part)
        .stdin(std::process::Stdio::piped())
        .spawn()
        .map_err(|e| format!("zstd: {e}"))?;
    let written = (|| {
        let w = std::io::BufWriter::with_capacity(1 << 20, zstd.stdin.take().unwrap());
        let mut b = tar::Builder::new(w);
        for (name, path) in files {
            let data = std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
            let mut h =
                crate::release::header(tar::EntryType::Regular, 0o644, data.len() as u64, 0);
            b.append_data(&mut h, name, &data[..])
                .map_err(|e| format!("{name}: {e}"))?;
        }
        let mut w = b.into_inner().map_err(|e| e.to_string())?;
        w.flush().map_err(|e| e.to_string())
    })();
    let st = zstd.wait().map_err(|e| e.to_string())?;
    written?;
    if !st.success() {
        return Err(format!("zstd: {st}"));
    }
    std::fs::rename(&part, out).map_err(|e| format!("{}: {e}", out.display()))
}

/// The CDN repository's state for one channel.
#[derive(Debug, Default)]
struct Remote {
    release: bool,
    assets: BTreeSet<String>,
    index: Option<Index>,
}

/// One write to GitHub.
#[derive(Debug, PartialEq)]
enum Action {
    CreateRelease { title: String, notes: String },
    Upload { from: PathBuf, name: String },
    UploadIndex { json: String },
}

/// The writes that publish `objects` on `channel`'s release (FR3, FR6): the release if it is
/// missing, every object (and `extra` asset, such as an object's Lake files) it lacks, and the
/// index when it gains an entry. An object of a project the index already names with another
/// digest or other Lake files is refused: what a published project names never changes, and a
/// new build of it is a new revision.
fn plan(
    remote: &Remote,
    channel: &Channel,
    objects: &[(Entry, PathBuf)],
    extra: &[(String, PathBuf)],
) -> Result<Vec<Action>, String> {
    let mut index = match &remote.index {
        Some(i) if i.channel != *channel => {
            return Err(format!(
                "{}: the release's index is for {:?}, not {:?} (spec 037 FR2)",
                channel.tag(),
                i.channel,
                channel
            ));
        }
        Some(i) => i.clone(),
        None => Index {
            schema: SCHEMA,
            channel: channel.clone(),
            objects: Vec::new(),
        },
    };
    let mut actions = Vec::new();
    if !remote.release {
        actions.push(Action::CreateRelease {
            title: format!("slean-cdn {}", channel.tag()),
            notes: format!(
                "Prebuilt slean databases for Lean {} ({}), database format {}, value store layout {} (spec 037). Fetched by slean; see index.json.",
                channel.lean_version, channel.lean_githash, channel.format, channel.layout
            ),
        });
    }
    let mut grew = remote.index.is_none();
    for (e, from) in objects {
        match index.find(&e.project) {
            Some(old) if old.digest != e.digest || old.lake_files != e.lake_files => {
                return Err(format!(
                    "{} is published as {}; this object is {}: a published project never changes (spec 037 FR3), publish a new revision",
                    e.project, old.digest, e.digest
                ));
            }
            Some(_) => {}
            None => {
                index.objects.push(e.clone());
                grew = true;
            }
        }
        if !remote.assets.contains(&e.file_name()) {
            actions.push(Action::Upload {
                from: from.clone(),
                name: e.file_name(),
            });
        }
    }
    for (name, from) in extra {
        if !remote.assets.contains(name) {
            actions.push(Action::Upload {
                from: from.clone(),
                name: name.clone(),
            });
        }
    }
    if grew {
        index.objects.sort_by(|a, b| a.project.cmp(&b.project));
        actions.push(Action::UploadIndex {
            json: serde_json::to_string_pretty(&index).unwrap() + "\n",
        });
    }
    Ok(actions)
}

fn publish(args: &Args) -> Result<(), String> {
    let mirror = args.value("mirror").map(PathBuf::from);
    let repo = match &mirror {
        Some(_) => "",
        None => args
            .value("repo")
            .ok_or("--repo OWNER/REPO or --mirror DIR")?,
    };
    let dry = args.has("dry-run");
    let mut objects = Vec::new();
    let mut channel: Option<Channel> = None;
    for (k, v) in &args.flags {
        if k != "object" {
            continue;
        }
        let v = v.as_deref().unwrap_or_default();
        let (project, file) = v.split_once('=').ok_or("--object PROJECT=FILE")?;
        let (c, mut e) = entry_of(Path::new(file), project)?;
        // DEC-5: the revisions `cdn build` recorded beside the object.
        let sidecar = format!("{file}.packages.json");
        if let Ok(text) = std::fs::read_to_string(&sidecar) {
            e.packages = serde_json::from_str(&text).map_err(|err| format!("{sidecar}: {err}"))?;
        }
        if channel.as_ref().is_some_and(|ch| *ch != c) {
            return Err(format!(
                "{file}: another channel than the other objects' ({}); publish channels apart",
                c.tag()
            ));
        }
        channel = Some(c);
        objects.push((e, PathBuf::from(file)));
    }
    let channel = channel.ok_or("cdn publish: at least one --object PROJECT=FILE")?;
    let mut extra = Vec::new();
    for (k, v) in &args.flags {
        if k != "lake-files" {
            continue;
        }
        let v = v.as_deref().unwrap_or_default();
        let (project, file) = v.split_once('=').ok_or("--lake-files PROJECT=FILE")?;
        let Some((e, _)) = objects.iter_mut().find(|(e, _)| e.project == project) else {
            return Err(format!("--lake-files {project}: no --object {project}=..."));
        };
        let (size, digest) = slean_cdn::digest_file(Path::new(file))?;
        let asset = slean_cdn::Asset {
            name: e.lake_files_name(),
            size,
            digest,
        };
        extra.push((asset.name.clone(), PathBuf::from(file)));
        e.lake_files = Some(asset);
    }
    let tag = channel.tag();
    let remote = match &mirror {
        Some(m) => read_mirror(&m.join(&tag))?,
        None => read_remote(repo, &tag)?,
    };
    let actions = plan(&remote, &channel, &objects, &extra)?;
    if actions.is_empty() {
        eprintln!("cdn: {tag}: already published");
        return Ok(());
    }
    if let Some(m) = &mirror {
        let dir = m.join(&tag);
        for a in &actions {
            apply_mirror(a, &dir, dry)?;
        }
        eprintln!("cdn: {tag}: published to file://{}", dir.display());
        return Ok(());
    }
    let work = std::env::temp_dir().join(format!("slean-cdn-publish-{}", std::process::id()));
    std::fs::create_dir_all(&work).map_err(|e| e.to_string())?;
    let r = (|| {
        for a in &actions {
            let argv = gh_argv(a, repo, &tag, &work)?;
            if dry {
                println!("would run: gh {}", argv.join(" "));
                continue;
            }
            crate::release::gh(&argv.iter().map(String::as_str).collect::<Vec<_>>())?;
            eprintln!("cdn: ran gh {} {}", argv[0], argv[1]);
        }
        Ok::<(), String>(())
    })();
    let _ = std::fs::remove_dir_all(&work);
    r
}

/// A local mirror of a channel's release (`--mirror DIR`: `DIR/<tag>/`), which a fetcher reads as
/// `file://DIR/<tag>` (FR4): what it holds, as [`read_remote`] reads a release.
fn read_mirror(dir: &Path) -> Result<Remote, String> {
    if !dir.is_dir() {
        return Ok(Remote::default());
    }
    let assets: BTreeSet<String> = std::fs::read_dir(dir)
        .map_err(|e| format!("{}: {e}", dir.display()))?
        .filter_map(|e| e.ok())
        .map(|e| e.file_name().to_string_lossy().to_string())
        .collect();
    let index = if assets.contains("index.json") {
        let text = std::fs::read_to_string(dir.join("index.json")).map_err(|e| e.to_string())?;
        let known = slean_cdn::Known {
            formats: &[slean_db::format::VERSION],
            layouts: &[LAYOUT],
        };
        Some(Index::parse(&text, known)?)
    } else {
        None
    };
    Ok(Remote {
        release: true,
        assets,
        index,
    })
}

/// One write to a local mirror: as on GitHub, an object is never replaced, the index is.
fn apply_mirror(a: &Action, dir: &Path, dry: bool) -> Result<(), String> {
    if dry {
        println!("would write: {a:?} in {}", dir.display());
        return Ok(());
    }
    std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    match a {
        Action::CreateRelease { .. } => Ok(()),
        Action::Upload { from, name } => {
            let to = dir.join(name);
            if to.exists() {
                return Err(format!(
                    "{}: an object is never replaced (FR3)",
                    to.display()
                ));
            }
            std::fs::copy(from, &to)
                .map(drop)
                .map_err(|e| format!("{}: {e}", to.display()))
        }
        Action::UploadIndex { json } => {
            let part = dir.join("index.json.part");
            std::fs::write(&part, json).map_err(|e| e.to_string())?;
            std::fs::rename(&part, dir.join("index.json")).map_err(|e| e.to_string())
        }
    }
}

/// The gh call for one write; an uploaded file is staged in `work` under its asset name (gh names
/// an asset after its file).
fn gh_argv(a: &Action, repo: &str, tag: &str, work: &Path) -> Result<Vec<String>, String> {
    let s = |v: &[&str]| v.iter().map(|x| x.to_string()).collect::<Vec<_>>();
    Ok(match a {
        Action::CreateRelease { title, notes } => s(&[
            "release",
            "create",
            tag,
            "--repo",
            repo,
            "--title",
            title,
            "--notes",
            notes,
            "--latest=false",
        ]),
        Action::Upload { from, name } => {
            let staged = work.join(name);
            if std::fs::hard_link(from, &staged).is_err() {
                std::fs::copy(from, &staged).map_err(|e| format!("{}: {e}", from.display()))?;
            }
            s(&[
                "release",
                "upload",
                tag,
                "--repo",
                repo,
                &staged.display().to_string(),
            ])
        }
        Action::UploadIndex { json } => {
            let staged = work.join("index.json");
            std::fs::write(&staged, json).map_err(|e| e.to_string())?;
            s(&[
                "release",
                "upload",
                tag,
                "--repo",
                repo,
                "--clobber",
                &staged.display().to_string(),
            ])
        }
    })
}

/// The channel release's assets and index, through gh.
fn read_remote(repo: &str, tag: &str) -> Result<Remote, String> {
    let view = crate::release::gh(&["release", "view", tag, "--repo", repo, "--json", "assets"]);
    let Ok(view) = view else {
        return Ok(Remote::default());
    };
    let v: serde_json::Value = serde_json::from_str(&view).map_err(|e| e.to_string())?;
    let assets: BTreeSet<String> = v["assets"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(|a| a["name"].as_str().map(str::to_string))
        .collect();
    let index = if assets.contains("index.json") {
        let text = crate::release::gh(&[
            "release",
            "download",
            tag,
            "--repo",
            repo,
            "--pattern",
            "index.json",
            "--output",
            "-",
        ])?;
        let known = slean_cdn::Known {
            formats: &[slean_db::format::VERSION],
            layouts: &[LAYOUT],
        };
        Some(Index::parse(&text, known)?)
    } else {
        None
    };
    Ok(Remote {
        release: true,
        assets,
        index,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn channel() -> Channel {
        Channel {
            lean_version: "4.36.0".into(),
            lean_githash: "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9".into(),
            format: 6,
            layout: 1,
        }
    }

    fn entry(project: &str, d: char) -> Entry {
        Entry {
            project: project.into(),
            digest: d.to_string().repeat(64),
            size: 1,
            content_id: "c".repeat(32),
            roots: vec![],
            modules: vec!["Init".into()],
            modules_asset: None,
            lake_files: None,
            packages: vec![],
            base: None,
        }
    }

    /// spec 037 DEC-4: a module's Lake files are every file Lake wrote for it in its package's
    /// `lib/lean` and `ir` but the regions the value store holds, under `<package>/...` (the workspace
    /// is its directory name); a module no package holds has none.
    #[test]
    fn lake_files_are_every_file_but_the_stores() {
        let d = std::env::temp_dir().join(format!("slean-cdn-lake-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let ws = d.join("ws");
        let file = |p: &str| {
            let p = ws.join(p);
            std::fs::create_dir_all(p.parent().unwrap()).unwrap();
            std::fs::write(p, "x").unwrap();
        };
        for ext in [
            "olean",
            "olean.server",
            "olean.private",
            "ir",
            "ir.sig",
            "trace",
            "ilean",
            "olean.hash",
        ] {
            file(&format!(".lake/build/lib/lean/A/B.{ext}"));
        }
        for ext in [
            "c",
            "c.hash",
            "setup.json",
            "c.o.export",
            "c.o.export.trace",
        ] {
            file(&format!(".lake/build/ir/A/B.{ext}"));
        }
        file(".lake/build/lib/lean/A/BC.trace");
        file(".lake/packages/dep/.lake/build/lib/lean/D.olean");
        file(".lake/packages/dep/.lake/build/lib/lean/D.trace");
        let modules = ["A.B".to_string(), "D".to_string(), "Init".to_string()];
        let names: Vec<String> = lake_files(&ws, &modules)
            .unwrap()
            .into_iter()
            .map(|(n, _)| n)
            .collect();
        assert_eq!(
            names,
            [
                "dep/lib/lean/D.trace",
                "ws/ir/A/B.c",
                "ws/ir/A/B.c.hash",
                "ws/ir/A/B.setup.json",
                "ws/lib/lean/A/B.ilean",
                "ws/lib/lean/A/B.olean.hash",
                "ws/lib/lean/A/B.trace",
            ]
        );
        let _ = std::fs::remove_dir_all(d);
    }

    /// spec 037 FR3, FR6: a first publish creates the channel's release (never the latest), uploads
    /// the object and the index; publishing it again does nothing; a new project adds its object
    /// and an index entry; another object for a published project is refused, and so is an index
    /// of another channel.
    #[test]
    fn cdn_publish_adds_objects_and_never_changes_a_project() {
        let ch = channel();
        let lean = (entry("lean", 'a'), PathBuf::from("/x/lean.slean"));
        let first = plan(&Remote::default(), &ch, std::slice::from_ref(&lean), &[]).unwrap();
        assert!(matches!(first[0], Action::CreateRelease { .. }));
        assert_eq!(
            first[1],
            Action::Upload {
                from: PathBuf::from("/x/lean.slean"),
                name: format!("{}.slean", "a".repeat(64))
            }
        );
        let Action::UploadIndex { json } = &first[2] else {
            panic!("{first:?}")
        };
        let index: Index = serde_json::from_str(json).unwrap();
        assert_eq!(index.objects, [lean.0.clone()]);
        let published = Remote {
            release: true,
            assets: [lean.0.file_name(), "index.json".to_string()].into(),
            index: Some(index.clone()),
        };
        assert_eq!(
            plan(&published, &ch, std::slice::from_ref(&lean), &[]).unwrap(),
            []
        );
        let mathlib = (entry("mathlib@v4.36.0", 'b'), PathBuf::from("/x/m.slean"));
        let more = plan(&published, &ch, &[lean.clone(), mathlib.clone()], &[]).unwrap();
        assert_eq!(more.len(), 2, "{more:?}");
        assert!(matches!(&more[0], Action::Upload { name, .. } if *name == mathlib.0.file_name()));
        let Action::UploadIndex { json } = &more[1] else {
            panic!("{more:?}")
        };
        let grown: Index = serde_json::from_str(json).unwrap();
        assert_eq!(grown.objects.len(), 2);
        let changed = (entry("lean", 'd'), PathBuf::from("/x/lean2.slean"));
        assert!(plan(&published, &ch, &[changed], &[]).is_err());
        let other = Channel {
            lean_githash: "0".repeat(40),
            ..ch.clone()
        };
        assert!(plan(&published, &other, &[lean], &[]).is_err());
    }
}
