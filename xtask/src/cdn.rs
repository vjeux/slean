//! `cargo xtask cdn` (spec 035): publishes prebuilt `.slean` databases on the CDN repository's
//! GitHub Releases, one release per channel, with the channel's `index.json` (FR2, FR3, FR6).
//! Driven from our own machines through `gh`, as `xtask release` is (spec 035 DEC-1).

use crate::util::Args;
use slean_db::cdn::{Channel, Entry, Index, SCHEMA};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

pub const USAGE: &str =
    "  cdn publish --repo OWNER/REPO --object PROJECT=FILE [--object ...] [--dry-run]
      Publishes each .slean database FILE (`slean-db build --values`, then `pack`) as PROJECT
      (`lean`, `mathlib@v4.37.0`) on its channel's release of the CDN repository (spec 035):
      creates the release if it is missing (never the latest release), uploads the objects,
      named by their BLAKE3-256 digest, that it lacks, then the channel's index.json. Refuses to
      change the object a published project names. --lake-files attaches the project's Lake files
      (`cdn lake-files`) as `<digest>.lake.tar.zst` (spec 035 DEC-13). --dry-run prints the gh
      calls instead.
      --mirror DIR publishes to a local mirror, DIR/<channel tag>/, which a fetcher reads at
      file://DIR/<channel tag> (tests, and lake's use of the CDN, offline).
  cdn lake-files --workspace DIR --object FILE --out OUT
      Writes OUT, a tar.zst of the Lake files of FILE's modules in the built Lake workspace DIR:
      for each module, every file Lake wrote for it in its package's `.lake/build/lib/lean` and
      `.lake/build/ir` but the compacted regions the value store holds (spec 035 DEC-13), at
      `<package>/lib/lean/...` and `<package>/ir/...` (the workspace is its directory name).
  cdn build --workspace DIR --toolchain DIR --project PROJECT --out DIR [--over STORE]
      Builds PROJECT's object and Lake files from the Lake workspace DIR with the release
      toolchain DIR (spec 035 FR18; a channel of packs', FR22, with any toolchain whose Lean core
      is a package pack: its modules built for stock Lean, SLEAN_OLEAN=1, then each `.olean`'s
      module pack merged into one package pack in compact encoding): `lake build` there first,
      then the value store of every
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

/// The value store layout a channel names (spec 035 FR14): slean-db's own, so that a new layout is a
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
    let mut head = [0u8; 8];
    let is_pack = std::fs::File::open(path)
        .and_then(|mut f| std::io::Read::read_exact(&mut f, &mut head))
        .is_ok()
        && slean_pack::raw::is_pack(&head);
    if is_pack {
        return pack_entry_of(path, project);
    }
    let bytes = std::fs::read(path).map_err(|e| at(&e))?;
    let header = slean_db::format::parse_header(&bytes).map_err(|e| at(&e))?;
    let enc = slean_db::values::of_file(&bytes)
        .map_err(|e| at(&e))?
        .ok_or_else(|| at(&"no value store (`cdn build` writes one; spec 035 FR13)"))?;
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
        revision: slean_db::cdn::REVISION,
        pack: 0,
    };
    let (size, digest) = slean_db::cdn::digest_file(path)?;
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

/// The packages a published workspace pins (DEC-5): its own package at its checkout's commit,
/// then its manifest's (`slean_db::cdn::install::pins`).
fn publisher_pins(ws: &Path) -> Result<Vec<slean_db::cdn::PackageRev>, String> {
    let root = slean_db::cdn::install::packages(ws)?.remove(0).0;
    let rev = crate::release::git(ws, &["rev-parse", "HEAD"])?;
    let mut pins = vec![slean_db::cdn::PackageRev {
        name: root,
        rev: rev.trim().to_string(),
    }];
    pins.extend(slean_db::cdn::install::pins(ws)?);
    Ok(pins)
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
    // spec 035 FR22: a channel of packs' object is its modules' files (Lake's for stock Lean, which
    // the toolchain's Lake only checks are built) packed by this xtask: the same from any slean
    // toolchain of the Lean it reads, a source build's too.
    let packs = toolchain
        .join("lib/lean")
        .join(slean_db::cdn::CORE_PACK)
        .is_file();
    if !packs && !toolchain.join(crate::release::MANIFEST).is_file() {
        return Err(format!(
            "{}: not a release toolchain (no {}): objects are built with one (spec 035 FR18)",
            toolchain.display(),
            crate::release::MANIFEST
        ));
    }
    let over = args.value("over").map(Path::new);
    let (object, lake) = build_project(&ws, &toolchain, project, &out, over)?;
    println!(
        "cargo xtask cdn publish --repo OWNER/REPO --object {project}={} --lake-files {project}={}",
        object.display(),
        lake.display()
    );
    Ok(())
}

/// The object and Lake files of `project` (FR6) from the Lake workspace `ws`, after `toolchain`'s
/// `lake build` there: its value store on its own, or a delta over `over` (FR8), and its Lake
/// files, written to `out`, with the revisions it was built from beside the object (DEC-5).
/// Returns the object's and the Lake files' paths. `cdn build` first checks that `toolchain` is a
/// release's; integration checks building for a `file://` mirror may use any toolchain.
pub(crate) fn build_project(
    ws: &Path,
    toolchain: &Path,
    project: &str,
    out: &Path,
    over: Option<&Path>,
) -> Result<(PathBuf, PathBuf), String> {
    let (ws, toolchain, out) = (ws.to_path_buf(), toolchain.to_path_buf(), out.to_path_buf());
    // spec 035 FR22: a toolchain whose Lean core is a package pack publishes on a channel of packs.
    let packs = toolchain
        .join("lib/lean")
        .join(slean_db::cdn::CORE_PACK)
        .is_file();
    let t = std::time::Instant::now();
    let mut lake_build = std::process::Command::new(toolchain.join("bin/lake"));
    lake_build.arg("build").current_dir(&ws);
    if packs {
        // The modules as Lake writes them for stock Lean (their `.olean` files, `.hash` files and
        // traces): the object is made of the `.olean` files, the Lake files are the rest.
        lake_build.env("SLEAN_OLEAN", "1");
    }
    let st = lake_build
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
    if packs {
        let object = pack_object(&ws, &toolchain, project, &out, &libs)?;
        return finish_object(&ws, project, &out, object);
    }
    // spec 017 FR45: a toolchain whose Lean core is `lib/lean/.store.slean` has no `.olean` files
    // for it; the encoder reads module files, so the core is rebuilt from the store into a scratch
    // directory under `out` first (byte for byte the files the release replaced), which stands
    // for the toolchain's library in the search path (its first entry, as before).
    let core_lib = toolchain.join("lib/lean");
    let mut scratch_core = None;
    let core_dir = if !core_lib.join("Init.olean").is_file()
        && core_lib.join(slean_db::native::STORE_FILE).is_file()
    {
        let dir = out.join(".core-files");
        let _ = std::fs::remove_dir_all(&dir);
        let store = core_lib.join(slean_db::native::STORE_FILE);
        let s = store.display();
        let enc = slean_db::values::of_path(&store)
            .map_err(|e| format!("{s}: {e}"))?
            .ok_or_else(|| format!("{s}: no value store"))?;
        slean_db::values::decode(&enc)
            .and_then(|d| d.hydrate(&dir))
            .map_err(|e| format!("{s}: {e}"))?;
        scratch_core = Some(dir.clone());
        dir
    } else {
        core_lib
    };
    let mut search = vec![core_dir];
    search.extend(libs);
    let search = slean_olean::closure::SearchPath::new(search);
    let t = std::time::Instant::now();
    // The value store on its own (`values::to_file`: all a fetcher hydrates), or (`--over`, FR8)
    // a delta over a base store, the toolchain's Lean core: the base's modules in its order, then
    // the project's closure, whose modules the base has cost their table entries only.
    let enc = match over {
        None => {
            let closure = slean_olean::closure::open_closure(&search, &roots)
                .map_err(|e| format!("{project}: {e}"))?;
            slean_db::values::encode(&closure).map_err(|e| format!("{project}: {e}"))?
        }
        Some(bp) => {
            let b = bp.display();
            let base = slean_db::values::of_path(bp)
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
                    "{b}: its modules do not open in its order from this toolchain (spec 035 FR20)"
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
    if let Some(d) = scratch_core {
        let _ = std::fs::remove_dir_all(d);
    }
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
    finish_object(&ws, project, &out, object)
}

/// The rest of [`build_project`] once `object` is written: its Lake files and the revisions it
/// was built from.
fn finish_object(
    ws: &Path,
    project: &str,
    out: &Path,
    object: PathBuf,
) -> Result<(PathBuf, PathBuf), String> {
    let (_, entry) = entry_of(&object, project)?;
    let files = lake_files(ws, &entry.modules)?;
    let lake = out.join(format!("{project}.lake.tar.zst"));
    write_lake_files(&files, &lake)?;
    // DEC-5: the revisions it was built from, which `cdn publish` records in its entry.
    let pins = publisher_pins(&ws)?;
    let sidecar = out.join(format!("{project}.slean.packages.json"));
    std::fs::write(&sidecar, serde_json::to_string_pretty(&pins).unwrap())
        .map_err(|e| format!("{}: {e}", sidecar.display()))?;
    eprintln!(
        "cdn build: {} Lake files -> {}",
        files.len(),
        lake.display()
    );
    Ok((object, lake))
}

/// spec 035 FR22: the file beside a channel of packs' object that names its Lean (`cdn build` writes
/// it, `cdn publish` reads it: a pack names no Lean build).
const PACK_SIDECAR: &str = "channel.json";

/// spec 035 FR22: the object of a channel of packs, `OUT/PROJECT.slean`: the module pack of every
/// module the workspace's packages built (`libs`, their `.olean` files), merged into one package
/// pack (spec 017 FR53) in compact encoding (FR52), and beside it the Lean it was built with.
fn pack_object(
    ws: &Path,
    toolchain: &Path,
    project: &str,
    out: &Path,
    libs: &[PathBuf],
) -> Result<PathBuf, String> {
    use rayon::prelude::*;
    let t = std::time::Instant::now();
    let mut oleans: Vec<(PathBuf, PathBuf)> = Vec::new();
    for lib in libs {
        let mut files = Vec::new();
        crate::util::walk(lib, &mut files);
        for f in files {
            if f.extension().is_some_and(|x| x == "olean") {
                oleans.push((lib.clone(), f));
            }
        }
    }
    oleans.sort();
    let packs: Vec<Vec<u8>> = oleans
        .par_iter()
        .map(|(lib, olean)| crate::pack::convert_one(lib, olean, false).map(|(p, _)| p))
        .collect::<Result<_, _>>()?;
    let opened: Vec<slean_pack::raw::Pack> = packs
        .into_iter()
        .zip(&oleans)
        .map(|(b, (_, o))| {
            slean_pack::raw::Pack::open(std::sync::Arc::new(b))
                .map_err(|e| format!("{}: {e}", o.display()))
        })
        .collect::<Result<_, _>>()?;
    let refs: Vec<&slean_pack::raw::Pack> = opened.iter().collect();
    let raw = slean_pack::merge::package(&refs).map_err(|e| format!("{project}: {e}"))?;
    drop(refs);
    drop(opened);
    let raw_len = raw.len();
    let raw = slean_pack::raw::Pack::open(std::sync::Arc::new(raw))
        .map_err(|e| format!("{project}: {e}"))?;
    let compact = slean_pack::compact::encode(&raw, slean_pack::compact::RELEASE_LEVEL)
        .map_err(|e| format!("{project}: {e}"))?;
    std::fs::create_dir_all(out).map_err(|e| format!("{}: {e}", out.display()))?;
    let object = out.join(format!("{project}.slean"));
    std::fs::write(&object, &compact).map_err(|e| format!("{}: {e}", object.display()))?;
    let lean = toolchain.join("bin/lean");
    let ask = |flag: &str| -> Result<String, String> {
        let o = std::process::Command::new(&lean)
            .arg(flag)
            .output()
            .map_err(|e| format!("{}: {e}", lean.display()))?;
        Ok(String::from_utf8_lossy(&o.stdout).trim().to_string())
    };
    let version = ask("--short-version")?;
    let githash = ask("--githash")?;
    let channel = Channel::of_packs(&version, &githash);
    let sidecar = object.with_extension(format!("slean.{PACK_SIDECAR}"));
    std::fs::write(&sidecar, serde_json::to_string_pretty(&channel).unwrap())
        .map_err(|e| format!("{}: {e}", sidecar.display()))?;
    eprintln!(
        "cdn build: {} modules of {} as a package pack, {} MB compact ({} MB raw), channel {}, in {:.0} s",
        oleans.len(),
        ws.display(),
        compact.len() >> 20,
        raw_len >> 20,
        channel.tag(),
        t.elapsed().as_secs_f64()
    );
    Ok(object)
}

/// spec 035 FR22: a channel of packs' object's channel and index entry: its digest and size (of
/// the compact file), its pack's content id (the first 16 bytes), its modules (sorted), no base.
fn pack_entry_of(path: &Path, project: &str) -> Result<(Channel, Entry), String> {
    let at = |e: &dyn std::fmt::Display| format!("{}: {e}", path.display());
    let sidecar = path.with_extension(format!("slean.{PACK_SIDECAR}"));
    let channel: Channel = serde_json::from_str(
        &std::fs::read_to_string(&sidecar).map_err(|e| format!("{}: {e}", sidecar.display()))?,
    )
    .map_err(|e| format!("{}: {e}", sidecar.display()))?;
    let bytes = std::fs::read(path).map_err(|e| at(&e))?;
    let raw = if slean_pack::compact::is_compact(&bytes) {
        slean_pack::compact::decode_owned(bytes).map_err(|e| at(&e))?
    } else {
        bytes
    };
    let pack = slean_pack::raw::Pack::open(std::sync::Arc::new(raw)).map_err(|e| at(&e))?;
    let mut modules = slean_pack::adapter::module_names(&pack).map_err(|e| at(&e))?;
    modules.sort();
    modules.dedup();
    let (size, digest) = slean_db::cdn::digest_file(path)?;
    let hex = |b: &[u8]| b.iter().map(|x| format!("{x:02x}")).collect::<String>();
    let entry = Entry {
        project: project.to_string(),
        digest,
        size,
        content_id: hex(&pack.content_id[..16]),
        roots: vec![],
        modules,
        modules_asset: None,
        lake_files: None,
        packages: vec![],
        base: None,
    };
    Ok((channel, entry))
}

/// `cdn get` (FR4, DEC-4): a project's object and Lake files into a workspace.
fn get(args: &Args) -> Result<(), String> {
    let base = args.value("base").ok_or("--base URL")?;
    let ws = PathBuf::from(args.value("workspace").ok_or("--workspace DIR")?);
    let ws = ws
        .canonicalize()
        .map_err(|e| format!("{}: {e}", ws.display()))?;
    let packages = slean_db::cdn::install::packages(&ws)?;
    let fetcher = slean_db::cdn::Fetcher::new(base);
    let known = slean_db::cdn::Known {
        formats: &[slean_db::format::VERSION],
        layouts: &[LAYOUT],
        packs: &[slean_db::cdn::PACK],
    };
    let index = fetcher.fetch_index(known)?;
    // By name, or (DEC-5) the object for the revisions the workspace's manifest pins.
    let entry = match args.value("project") {
        Some(p) => index
            .find(p)
            .ok_or_else(|| format!("{base}: no {p} in its index"))?,
        None => {
            let pins = slean_db::cdn::install::pins(&ws)?;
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
    let over = args.value("over").map(Path::new);
    // spec 035 FR22: a channel of packs' object as a package pack; spec 017 FR45: a store's as a
    // package's `.store.slean` when Lake builds natively, else hydrated.
    let mode = if index.channel.pack != 0 {
        slean_db::cdn::install::Mode::Pack
    } else {
        slean_db::cdn::install::mode_from_env()
    };
    let done = slean_db::cdn::install::install(&object, &entry, &lake, over, &packages, mode)?;
    if let Some(s) = &done.store {
        eprintln!("cdn get: {project}: the object is {}", s.display());
    }
    let t = std::time::Instant::now();
    match slean_db::cdn::install::fill_store(&done, over, &packages)? {
        Some(0) => {}
        Some(n) => eprintln!(
            "cdn get: {project}: {n} modules into the region cache in {:.1} s",
            t.elapsed().as_secs_f64()
        ),
        None => {
            eprintln!("cdn get: {project}: no region cache (no writable cache directory)")
        }
    }
    eprintln!(
        "cdn get: {project}: {} modules into {}: {} files written, {} kept",
        done.modules,
        ws.display(),
        done.written,
        done.kept
    );
    Ok(())
}

/// The compacted regions of a module the value store holds (spec 017): a module's Lake files are
/// every other file Lake wrote for it (spec 035 DEC-13).
const STORE_EXTS: [&str; 5] = ["olean", "olean.server", "olean.private", "ir", "ir.sig"];

/// Native code Lake builds: never part of the Lake files (spec 035 DEC-13, spec 003 FR14).
const NATIVE: [&str; 6] = ["c.o", "c.o.export", "c.o.noexport", "o", "so", "dylib"];

/// The Lake files of `modules` in the built workspace `ws` (spec 035 DEC-13): (path in the archive,
/// file), sorted. A module is found in the package whose `lib/lean` holds its `.olean`; one that
/// no package holds (the toolchain's `Init`, `Lean`, ...) has none.
fn lake_files(ws: &Path, modules: &[String]) -> Result<Vec<(String, PathBuf)>, String> {
    let packages = slean_db::cdn::install::packages(ws)?;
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
                "{}: the release's index is for {:?}, not {:?} (spec 035 FR14)",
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
            notes: if channel.pack != 0 {
                format!(
                    "Prebuilt slean package packs for Lean {} ({}), pack revision {}, channel revision {} (spec 035 FR22). Fetched by slean; see index.json.",
                    channel.lean_version, channel.lean_githash, channel.pack, channel.revision
                )
            } else {
                format!(
                    "Prebuilt slean databases for Lean {} ({}), database format {}, value store layout {}, channel revision {} (spec 035). Fetched by slean; see index.json.",
                    channel.lean_version,
                    channel.lean_githash,
                    channel.format,
                    channel.layout,
                    channel.revision
                )
            },
        });
    }
    let mut grew = remote.index.is_none();
    for (e, from) in objects {
        // spec 035 DEC-16: a channel's objects are deltas over one Lean core; another core takes
        // another revision of the channel, so that the toolchains of each find their own objects.
        if let Some(b) = &e.base
            && let Some(other) = index
                .objects
                .iter()
                .filter_map(|o| o.base.as_ref())
                .find(|o| *o != b)
        {
            return Err(format!(
                "{}: {} holds deltas over the Lean core {other}; this object is a delta over {b}: a new Lean core takes a new channel revision (slean_db::cdn::REVISION, spec 035 DEC-16)",
                e.project,
                channel.tag()
            ));
        }
        match index.find(&e.project) {
            Some(old) if old.digest != e.digest || old.lake_files != e.lake_files => {
                return Err(format!(
                    "{} is published as {}; this object is {}: a published project never changes (spec 035 FR15), publish a new revision",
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
        let (size, digest) = slean_db::cdn::digest_file(Path::new(file))?;
        let asset = slean_db::cdn::Asset {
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
        let known = slean_db::cdn::Known {
            formats: &[slean_db::format::VERSION],
            layouts: &[LAYOUT],
            packs: &[slean_db::cdn::PACK],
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
        let known = slean_db::cdn::Known {
            formats: &[slean_db::format::VERSION],
            layouts: &[LAYOUT],
            packs: &[slean_db::cdn::PACK],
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
            lean_version: slean_base::lean_release::VERSION.into(),
            lean_githash: slean_base::lean_release::GITHASH.into(),
            format: 6,
            layout: 1,
            revision: 0,
            pack: 0,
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

    /// spec 035 DEC-13: a module's Lake files are every file Lake wrote for it in its package's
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

    /// spec 035 FR15, FR18: a first publish creates the channel's release (never the latest), uploads
    /// the object and the index; publishing it again does nothing; a new project adds its object
    /// and an index entry; another object for a published project is refused, and so is an index
    /// of another channel.
    /// spec 035 DEC-16: a channel holds deltas over one Lean core; an object over another core is
    /// refused, to be published in a new revision of the channel.
    #[test]
    fn a_new_lean_core_takes_a_new_channel_revision() {
        let ch = channel();
        let over = |p: &str, d: char, base: char| {
            let mut e = entry(p, d);
            e.base = Some(base.to_string().repeat(32));
            (e, PathBuf::from(format!("/x/{p}.slean")))
        };
        let first = plan(&Remote::default(), &ch, &[over("mathlib", 'a', '1')], &[]).unwrap();
        let Some(Action::UploadIndex { json }) = first.last() else {
            panic!("{first:?}")
        };
        let published = Remote {
            release: true,
            assets: Default::default(),
            index: Some(serde_json::from_str(json).unwrap()),
        };
        assert!(plan(&published, &ch, &[over("batteries", 'b', '1')], &[]).is_ok());
        let e = plan(&published, &ch, &[over("batteries", 'b', '2')], &[]).unwrap_err();
        assert!(e.contains("a new channel revision"), "{e}");
    }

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
        let mathlib = (
            entry(&format!("mathlib@{}", slean_base::lean_release::TAG), 'b'),
            PathBuf::from("/x/m.slean"),
        );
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
