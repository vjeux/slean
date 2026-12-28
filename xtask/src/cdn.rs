//! `cargo xtask cdn` (spec 035): publishes prebuilt `.slean` databases on the CDN repository's
//! GitHub Releases, one release per channel, with the channel's `index.json` (FR2, FR3, FR6).
//! Driven from our own machines through `gh`, as `xtask release` is (spec 035 DEC-1).

mod same;

use crate::util::Args;
use slean_base::names::Name;
use slean_base::part::Part;
use slean_pack::cdn::files::{self, File};
use slean_pack::cdn::{Channel, Entry, Index, SCHEMA};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

pub const USAGE: &str =
    "  cdn publish --repo OWNER/REPO --object PROJECT=FILE [--object ...] [--dry-run]
      Publishes each object FILE (`cdn build`: a compact package pack) as PROJECT (`lean`,
      `mathlib@` and the release's tag) on its channel's release of the CDN repository (spec 035): creates the
      release if it is missing (never the latest release), uploads the objects, named by their
      BLAKE3-256 digest, that it lacks, then the channel's index.json. Refuses to change the
      object a published project names. --lake-files attaches the project's Lake files (`cdn
      lake-files`) as `<digest>.lake.tar.zst` (spec 035 DEC-13), --files PROJECT=FILE the list of
      the files that it was made of (`cdn build` writes it) as `<digest>.files.zst` (FR54), also
      where the object is published already, without one. --dry-run prints the gh calls instead.
      --mirror DIR publishes to a local mirror, DIR/<channel tag>/, which a fetcher reads at
      file://DIR/<channel tag> (tests, and lake's use of the CDN, offline).
  cdn lake-files --workspace DIR --object FILE --out OUT
      Writes OUT, a tar.zst of the Lake files of FILE's modules in the built Lake workspace DIR:
      for each module, every file Lake wrote for it in its package's `.lake/build/lib/lean` and
      `.lake/build/ir` but the module files the object holds and its setup file (spec 035 DEC-13), at
      `<package>/lib/lean/...` and `<package>/ir/...` (the workspace is its directory name).
  cdn build --workspace DIR --toolchain DIR --project PROJECT --out DIR
      Builds PROJECT's object and Lake files from the Lake workspace DIR with the slean toolchain
      DIR (spec 035 FR18, FR22: a release's, or any whose Lean core is a package pack), where stock
      Lean compiled the modules (`lake exe cache get`, then its `lake build`; one that slean compiled
      is refused): `lake build` there first, which should find all of them, then each `.olean`'s
      module pack merged into one package pack holding their Lake files (FR23) in compact
      encoding, OUT/PROJECT.slean, their Lake files as OUT/PROJECT.lake.tar.zst (for an
      install with SLEAN_PACK=0), and the digest of each file that it was made of as
      OUT/PROJECT.files.zst (FR54); prints the `cdn publish` call that publishes the three.
  cdn get --base URL [--project PROJECT] --workspace DIR
      Fetches PROJECT's object and Lake files from the CDN release at URL (https or file), or,
      without --project, the object for the package revisions DIR's lake-manifest.json pins,
      checked (FR1, FR4), and puts them in the Lake workspace DIR without overwriting a file
      (DEC-4): the object as the package pack of the packages it holds (with SLEAN_PACK=0, each
      module's `.olean` files instead) and each module's Lake files in its package's
      `.lake/build`, so that `lake build` replays it. The reference for lake's own use of the CDN.
  cdn same A B [--workspace DIR]
      Whether two objects of one channel hold the same modules (spec 035 FR22): each module's files as each of them gives them back, and
      Lake's files, byte for byte, in whatever order the rows of the packs lie. With --workspace, a Lake workspace that official Lean
      built, each module's files have to be its own there, too. For what `cdn publish` refuses as another object than the published one.
  cdn entry FILE --project PROJECT
      Prints FILE's index entry and channel as JSON.
";

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let raw: Vec<String> = args.collect();
    let sub = raw.first().cloned().unwrap_or_default();
    let flags = [
        "repo",
        "object",
        "project",
        "lake-files",
        "files",
        "workspace",
        "out",
        "toolchain",
        "base",
        "mirror",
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
        "same" => same::run(&args),
        "get" => get(&args),
        "lake-files" => {
            let ws = PathBuf::from(args.value("workspace").ok_or("--workspace DIR")?);
            let file = PathBuf::from(args.value("object").ok_or("--object FILE")?);
            let out = PathBuf::from(args.value("out").ok_or("--out FILE")?);
            let (_, entry) = entry_of(&file, "")?;
            let modules: Vec<Name> = entry.modules.iter().map(|m| printed(m)).collect();
            let files = lake_files(&ws, &modules, false)?;
            write_lake_files(&files, &out)?;
            eprintln!(
                "cdn: {} Lake files of {} modules -> {}",
                files.len(),
                entry.modules.len(),
                out.display()
            );
            Ok(())
        }
        _ => Err(format!(
            "cdn: publish, entry, same or lake-files\n\n{USAGE}"
        )),
    }
}

/// The packages a published workspace pins (DEC-5): its own package at its checkout's commit,
/// then its manifest's (`slean_pack::cdn::install::pins`).
fn publisher_pins(ws: &Path) -> Result<Vec<slean_pack::cdn::PackageRev>, String> {
    let root = slean_pack::cdn::install::expected(ws)?;
    let root = root.packages[0].name.clone();
    let rev = crate::release::git(ws, &["rev-parse", "HEAD"])?;
    let mut pins = vec![slean_pack::cdn::PackageRev {
        name: root,
        rev: rev.trim().to_string(),
    }];
    pins.extend(slean_pack::cdn::install::pins(ws)?);
    Ok(pins)
}

/// The packages of a Lake workspace that have a library directory, the workspace's own first, each by what its files are
/// filed under ([`slean_base::layout::Layout::key`]).
fn package_libs(ws: &Path) -> Result<Vec<(String, PathBuf)>, String> {
    let packages = slean_pack::cdn::install::expected(ws)?.packages;
    let libs = packages.into_iter().map(|p| (p.key(), p.lib));
    Ok(libs.filter(|(_, lib)| lib.is_dir()).collect())
}

/// `cdn build` (FR6): a project's object and Lake files, from its workspace built by a slean
/// toolchain.
fn build(args: &Args) -> Result<(), String> {
    let ws = PathBuf::from(args.value("workspace").ok_or("--workspace DIR")?);
    let toolchain = PathBuf::from(args.value("toolchain").ok_or("--toolchain DIR")?);
    let project = args.value("project").ok_or("--project PROJECT")?;
    let out = PathBuf::from(args.value("out").ok_or("--out DIR")?);
    // spec 035 FR22: an object is its modules' files (Lake's for stock Lean, which the toolchain's
    // Lake only checks are built) packed by this xtask: the same from any slean toolchain of the
    // Lean it reads, a source build's too.
    let slean = toolchain
        .join("lib/lean")
        .join(slean_pack::cdn::CORE_PACK)
        .is_file();
    if !slean && !toolchain.join(crate::release::MANIFEST).is_file() {
        return Err(format!(
            "{}: not a slean toolchain (no lib/lean/{} or {}): objects are built with one (spec 035 FR18)",
            toolchain.display(),
            slean_pack::cdn::CORE_PACK,
            crate::release::MANIFEST
        ));
    }
    let (object, lake) = build_with(&ws, &toolchain, project, &out, true)?;
    println!(
        "cargo xtask cdn publish --repo OWNER/REPO --object {project}={} --lake-files {project}={} --files {project}={}",
        object.display(),
        lake.display(),
        out.join(format!("{project}.{FILES}")).display()
    );
    Ok(())
}

/// The object and Lake files of `project` (FR6, FR22) from the Lake workspace `ws`, after
/// `toolchain`'s `lake build` there (its modules built for stock Lean, `SLEAN_PACK=0`: their
/// `.olean` files, `.hash` files and traces): the module pack of every module the workspace's
/// packages built, merged into one compact package pack ([`pack_object`]), and its Lake files,
/// written to `out`, with the revisions it was built from beside the object (DEC-5). Returns the
/// object's and the Lake files' paths. `cdn build` first checks that `toolchain` is slean's;
/// integration checks building for a `file://` mirror may use any toolchain.
pub(crate) fn build_project(
    ws: &Path,
    toolchain: &Path,
    project: &str,
    out: &Path,
) -> Result<(PathBuf, PathBuf), String> {
    build_with(ws, toolchain, project, out, false)
}

/// [`build_project`], of modules that stock Lean compiled alone (`stock_s`).
fn build_with(
    ws: &Path,
    toolchain: &Path,
    project: &str,
    out: &Path,
    stock_s: bool,
) -> Result<(PathBuf, PathBuf), String> {
    let t = std::time::Instant::now();
    let st = slean_oracle::toolchain::users_command(toolchain.join("bin/lake"))
        .arg("build")
        .current_dir(ws)
        .env("SLEAN_PACK", "0")
        .status()
        .map_err(|e| format!("lake build: {e}"))?;
    if !st.success() {
        return Err(format!("lake build in {}: {st}", ws.display()));
    }
    eprintln!(
        "cdn build: lake build in {:.0} s",
        t.elapsed().as_secs_f64()
    );
    let libs = package_libs(ws)?;
    let (object, files) = pack_object(ws, toolchain, project, out, &libs, stock_s)?;
    let lake = out.join(format!("{project}.lake.tar.zst"));
    write_lake_files(&files, &lake)?;
    // DEC-5: the revisions it was built from, which `cdn publish` records in its entry.
    let pins = publisher_pins(ws)?;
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

/// spec 035 FR22: the file beside an object that names its Lean (`cdn build` writes it, `cdn
/// publish` reads it: a pack names no Lean build).
const PACK_SIDECAR: &str = "channel.json";

/// spec 035 FR54: the ending of the file beside an object that lists what it was made of.
const FILES: &str = "files.zst";

/// spec 035 FR54: the files of the modules `oleans` (each the library directory of its package, its `.olean` file there, and its package's key).
fn files_of(oleans: &[(&PathBuf, PathBuf, &str)]) -> Result<Vec<File>, String> {
    use rayon::prelude::*;
    let all = oleans.par_iter().flat_map_iter(|(lib, olean, package)| {
        let there = files::KINDS.map(|kind| kind.beside(olean)).into_iter();
        there.filter(|f| f.is_file()).map(move |f| {
            let place = f.strip_prefix(lib).map_err(|e| e.to_string())?;
            File::read(format!("{package}/lib/lean/{}", place.display()), &f)
        })
    });
    all.collect()
}

/// Whether `files` are of the modules that the object of `entry` holds, all of them and no other.
fn are_of(files: &[File], entry: &Entry) -> bool {
    let module = |f: &File| {
        let (_, file) = f.at.split_once("/lib/lean/")?;
        let (stem, part) = Part::split(file)?;
        (part == Part::Olean).then(|| stem.to_string())
    };
    let there: BTreeSet<String> = files.iter().filter_map(module).collect();
    let stem = |m: &String| slean_base::modname::stem(&printed(m)).to_string();
    there == entry.modules.iter().map(stem).collect()
}

/// spec 035 FR22: the object `OUT/PROJECT.slean`: the module pack of every module the workspace's
/// packages built (`libs`, their `.olean` files), merged into one package pack (spec 017 FR53)
/// holding its modules' Lake files (FR23), in compact encoding (FR52), and beside it the Lean it
/// was built with. Returns it and its modules' Lake files ([`lake_files`]).
#[allow(clippy::type_complexity)]
fn pack_object(
    ws: &Path,
    toolchain: &Path,
    project: &str,
    out: &Path,
    libs: &[(String, PathBuf)],
    stock_s: bool,
) -> Result<(PathBuf, LakeFiles), String> {
    use rayon::prelude::*;
    // spec 017 FR73: the object says that a slean with this one's number built its modules.
    let core = toolchain.join("lib/lean").join(slean_pack::install::CORE);
    if slean_pack::held::is_another_s(&core) {
        return Err(format!(
            "{}: another slean's: build the object with a toolchain of this source",
            toolchain.display()
        ));
    }
    let t = std::time::Instant::now();
    let mut oleans: Vec<(&PathBuf, PathBuf, &str)> = Vec::new();
    for (package, lib) in libs {
        let mut files = Vec::new();
        crate::util::walk(lib, &mut files);
        for f in files {
            if f.extension().is_some_and(|x| x == "olean") {
                oleans.push((lib, f, package));
            }
        }
    }
    oleans.sort();
    let list = files::packed(files_of(&oleans)?)?;
    let packs: Vec<Vec<u8>> = oleans
        .par_iter()
        .map(|(lib, olean, _)| crate::pack::convert_one(lib, olean, false).map(|(p, _)| p))
        .collect::<Result<_, _>>()?;
    let opened: Vec<slean_pack::raw::Pack> = packs
        .into_iter()
        .zip(&oleans)
        .map(|(b, (_, o, _))| {
            slean_pack::raw::Pack::of_bytes(b).map_err(|e| format!("{}: {e}", o.display()))
        })
        .collect::<Result<_, _>>()?;
    // (each with its package, for whose directory it's installed: FR22)
    let modules = oleans.iter().map(|(_, _, package)| *package).zip(&opened);
    let raw = slean_pack::merge::packages_of(modules).map_err(|e| format!("{project}: {e}"))?;
    drop(opened);
    // FR23: its modules' Lake files in its own sections, so that an install as a package pack
    // fetches it alone.
    let pack = slean_pack::raw::Pack::of_bytes(raw).map_err(|e| format!("{project}: {e}"))?;
    let mut modules =
        slean_pack::adapter::module_names(&pack).map_err(|e| format!("{project}: {e}"))?;
    modules.sort();
    modules.dedup();
    let files = lake_files(ws, &modules, stock_s)?;
    let raw = slean_pack::cdn::install::with_lake_files(pack.bytes(), files.clone())
        .map_err(|e| format!("{project}: {e}"))?;
    drop(pack);
    names_no_path_of(ws, project, &raw)?;
    let raw_len = raw.len();
    let raw = slean_pack::raw::Pack::of_bytes(raw).map_err(|e| format!("{project}: {e}"))?;
    let compact = slean_pack::compact::encode(&raw, slean_pack::compact::RELEASE_LEVEL)
        .map_err(|e| format!("{project}: {e}"))?;
    std::fs::create_dir_all(out).map_err(|e| format!("{}: {e}", out.display()))?;
    let object = out.join(format!("{project}.slean"));
    std::fs::write(&object, &compact).map_err(|e| format!("{}: {e}", object.display()))?;
    let beside = out.join(format!("{project}.{FILES}"));
    std::fs::write(&beside, list).map_err(|e| format!("{}: {e}", beside.display()))?;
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
    let channel = Channel::of(&version, &githash);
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
    Ok((object, files))
}

/// An object's channel and index entry (FR1, FR2, FR22): its digest and size (of the compact
/// file), its pack's content id (the first 16 bytes), its modules (sorted); its channel from the
/// file `cdn build` wrote beside it.
fn entry_of(path: &Path, project: &str) -> Result<(Channel, Entry), String> {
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
    let pack = slean_pack::raw::Pack::of_bytes(raw).map_err(|e| {
        at(&format!(
            "not a pack (`cdn build` writes one; spec 035 FR22): {e}"
        ))
    })?;
    let modules = slean_pack::adapter::module_names(&pack).map_err(|e| at(&e))?;
    let mut modules: Vec<String> = modules.iter().map(Name::to_string).collect();
    modules.sort();
    modules.dedup();
    // FR23: whether it holds its modules' Lake files (`cdn build` puts them in).
    let lake_files_in_pack = pack
        .sections
        .iter()
        .any(|s| s.kind == slean_pack::format::SectionKind::LakeTraces && s.rows > 0);
    let (size, digest) = slean_pack::cdn::digest_file(path)?;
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
        lake_files_in_pack,
        files: None,
        packages: vec![],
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
    let packages = slean_pack::cdn::install::expected(&ws)?;
    let fetcher = slean_pack::cdn::Fetcher::new(base)?;
    let index = fetcher.fetch_index()?;
    // By name, or (DEC-5) the object for the revisions the workspace's manifest pins.
    let entry = match args.value("project") {
        Some(p) => index
            .find(p)
            .ok_or_else(|| format!("{base}: no {p} in its index"))?,
        None => {
            let pins = slean_pack::cdn::install::pins(&ws)?;
            index.for_pins(&pins).ok_or_else(|| {
                format!("{base}: no object for the revisions {} pins", ws.display())
            })?
        }
    }
    .clone();
    let project = entry.project.as_str();
    let object = fetcher.fetch(&entry)?;
    // spec 035 FR22, spec 017 FR45: the object as a package pack, or with `SLEAN_PACK=0` its
    // modules' `.olean` files; FR23: an object holding its Lake files installs as a package pack
    // without them.
    let mode = slean_pack::cdn::install::mode_from_env();
    let lake = if mode == slean_pack::cdn::install::Mode::Pack && entry.lake_files_in_pack {
        None
    } else {
        Some(
            fetcher
                .fetch_lake_files(&entry)?
                .ok_or_else(|| format!("{project}: no Lake files in the index"))?,
        )
    };
    let done =
        slean_pack::cdn::install::install(&object, &entry, lake.as_deref(), &packages, mode)?;
    if let Some(p) = &done.pack {
        eprintln!("cdn get: {project}: the object is {}", p.display());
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

/// Whether `name`, a file of a module in its package's build directory, is one of its Lake files (spec 035 DEC-13): what
/// Lake wrote for it, but for
/// - the files that an object holds (spec 017 FR50);
/// - what Lake gives a run of `lean` or `leanir`: written anew before each, it names every file that the module reads by
///   its path on this machine, half a megabyte for a module of Mathlib;
/// - native code and what Lake keeps of it, which Lake compiles again from the C (spec 003 FR14).
fn is_lake_file(name: &str) -> bool {
    let native = |p: Part| matches!(p, Part::Object | Part::HidingObject | Part::BitcodeObject);
    let kept = [".hash", ".trace"].iter().find_map(|k| {
        let (_, of) = Part::split(name.strip_suffix(k)?)?;
        native(of).then_some(())
    });
    kept.is_none()
        && Part::split(name).is_none_or(|(_, p)| {
            p.level().is_none() && !native(p) && !matches!(p, Part::Setup | Part::IrSetup)
        })
}

/// The module that an index names so.
fn printed(module: &str) -> Name {
    slean_base::names::printed(module).collect()
}

/// The Lake files of `modules` in the built workspace `ws` (spec 035 DEC-13): (path in the archive,
/// file), sorted. A module is found in the package whose `lib/lean` holds its `.olean`; one that
/// no package holds (the toolchain's `Init`, `Lean`, ...) has none.
fn lake_files(ws: &Path, modules: &[Name], stock_s: bool) -> Result<LakeFiles, String> {
    let packages = slean_pack::cdn::install::expected(ws)?.packages;
    let mut listings: std::collections::HashMap<PathBuf, Vec<String>> = Default::default();
    let mut out = Vec::new();
    for m in modules {
        let rel = slean_base::modname::stem(m);
        let holds = |p: &&slean_base::layout::Layout| Part::Olean.at(p.lib.join(&rel)).is_file();
        let Some(package) = packages.iter().find(holds) else {
            continue;
        };
        let (pkg, build) = (package.key(), &package.build);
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
            for name in &listings[&d] {
                if Part::module_of(name) != Some(last) || !is_lake_file(name) {
                    continue;
                }
                let inner = if dir.is_empty() {
                    name.clone()
                } else {
                    format!("{dir}/{name}")
                };
                let path = d.join(name);
                let data = std::fs::read(&path).map_err(|e| format!("{}: {e}", path.display()))?;
                let data = if Part::Trace.is(&path) || Part::IrTrace.is(&path) {
                    published_trace(&path, data, stock_s)?
                } else {
                    data
                };
                out.push((format!("{pkg}/{sub}/{inner}"), data));
            }
        }
    }
    out.sort();
    Ok(out)
}

/// The Lake files of an object's modules: where each lies, `<package>/lib/lean/...` or `<package>/ir/...`, and
/// what it holds.
type LakeFiles = Vec<(String, Vec<u8>)>;

/// The trace of a module as it is published, as Mathlib's cache writes it: without the command that built the
/// module, which Lake logs there, and without the list of its inputs, which Lake only writes; both name paths
/// of this machine. That of a module slean compiled is refused where only stock Lean's are wanted
/// (`stock_s`; spec 035 FR22).
fn published_trace(path: &Path, data: Vec<u8>, stock_s: bool) -> Result<Vec<u8>, String> {
    let failed = |e: &dyn std::fmt::Display| format!("{}: {e}", path.display());
    let text = String::from_utf8(data).map_err(|e| failed(&e))?;
    if stock_s && slean_base::made::by(&text) != slean_base::made::By::Stock {
        return Err(failed(
            &"slean compiled this module; stock Lean's are published (RELEASE.md: `lake exe cache get`, then stock Lean's `lake build`)",
        ));
    }
    let mut trace: serde_json::Value = serde_json::from_str(&text).map_err(|e| failed(&e))?;
    let mut held = 0;
    let command =
        |e: &serde_json::Value| e["message"].as_str().is_some_and(|m| m.starts_with(".> "));
    for (list, dropped) in [
        ("log", &command as &dyn Fn(&serde_json::Value) -> bool),
        ("inputs", &|_| true),
    ] {
        if let Some(list) = trace.get_mut(list).and_then(|l| l.as_array_mut()) {
            held += list.iter().filter(|e| dropped(e)).count();
            list.retain(|e| !dropped(e));
        }
    }
    if held == 0 {
        return Ok(text.into_bytes());
    }
    // (slean's number is a trace's first property: spec 017 FR73)
    if let Some(trace) = trace.as_object_mut() {
        trace.remove("slean");
    }
    let cleaned = serde_json::to_string_pretty(&trace).map_err(|e| failed(&e))?;
    Ok(match text.starts_with(slean_base::made::trace_start()) {
        true => format!("{}{}", slean_base::made::trace_start(), &cleaned[1..]).into_bytes(),
        false => cleaned.into_bytes(),
    })
}

/// An object is public, so nothing in it names a path of the machine that made it: neither the workspace's nor
/// the user's.
fn names_no_path_of(ws: &Path, project: &str, object: &[u8]) -> Result<(), String> {
    let home = std::env::var_os("HOME").map(PathBuf::from);
    let paths = [Some(ws.to_path_buf()), ws.canonicalize().ok(), home];
    for path in paths.into_iter().flatten() {
        let path = path.display().to_string();
        if path.len() > 1
            && let Some(at) = memchr::memmem::find(object, path.as_bytes())
        {
            let near = &object[at.saturating_sub(60)..(at + path.len() + 60).min(object.len())];
            return Err(format!(
                "{project}: the object names `{path}`, a path of this machine: {}",
                String::from_utf8_lossy(near)
            ));
        }
    }
    Ok(())
}

/// Writes `files` as a deterministic tar (sorted, mtime 0, mode 0644, owner 0) through `zstd -19`.
fn write_lake_files(files: &[(String, Vec<u8>)], out: &Path) -> Result<(), String> {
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
        for (name, data) in files {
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
/// index when it gains an entry, or one that's there the list of what its object was made of
/// (FR54). An object of a project the index already names with another digest, other Lake files
/// or another list is refused: what a published project names never changes, and a new build of
/// it is a new revision.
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
            notes: format!(
                "Prebuilt slean package packs for Lean {} ({}), pack revision {}, channel revision {} (spec 035 FR22). Fetched by slean; see index.json.",
                channel.lean_version, channel.lean_githash, channel.pack, channel.revision
            ),
        });
    }
    let mut grew = remote.index.is_none();
    for (e, from) in objects {
        let is_another = |old: &Entry| {
            let lists = old.files.as_ref().zip(e.files.as_ref());
            old.digest != e.digest
                || old.lake_files != e.lake_files
                || lists.is_some_and(|(old, new)| old != new)
        };
        match index
            .objects
            .iter_mut()
            .find(|old| old.project == e.project)
        {
            Some(old) if is_another(old) => {
                return Err(format!(
                    "{} is published as {}; this object is {}: a published project never changes (spec 035 FR15). `cdn same` says whether they hold \
                     the same: then the published one stays; else publish a new revision",
                    e.project, old.digest, e.digest
                ));
            }
            Some(old) if old.files.is_none() && e.files.is_some() => {
                old.files.clone_from(&e.files);
                grew = true;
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
        let is_list = match k.as_str() {
            "lake-files" => false,
            "files" => true,
            _ => continue,
        };
        let v = v.as_deref().unwrap_or_default();
        let (project, file) = v
            .split_once('=')
            .ok_or_else(|| format!("--{k} PROJECT=FILE"))?;
        let Some((e, _)) = objects.iter_mut().find(|(e, _)| e.project == project) else {
            return Err(format!("--{k} {project}: no --object {project}=..."));
        };
        let (size, digest) = slean_pack::cdn::digest_file(Path::new(file))?;
        let name = match is_list {
            true => e.files_name(),
            false => e.lake_files_name(),
        };
        let asset = slean_pack::cdn::Asset { name, size, digest };
        extra.push((asset.name.clone(), PathBuf::from(file)));
        if is_list {
            let list = std::fs::read(file).map_err(|e| format!("{file}: {e}"))?;
            if !are_of(&files::unpacked(&list)?, e) {
                return Err(format!(
                    "{file}: the files of other modules than {project}'s object holds"
                ));
            }
            e.files = Some(asset);
        } else {
            e.lake_files = Some(asset);
        }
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
        Some(Index::parse(&text)?)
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
        Some(Index::parse(&text)?)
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
        Channel::of(
            slean_base::lean_release::VERSION,
            slean_base::lean_release::GITHASH,
        )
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
            lake_files_in_pack: false,
            files: None,
            packages: vec![],
        }
    }

    /// spec 035 DEC-13: a module's Lake files are every file Lake wrote for it in its package's
    /// `lib/lean` and `ir` but the module files the object holds and its setup file, under
    /// `<package>/...` (the workspace is its directory name); a module no package holds has none.
    #[test]
    fn lake_files_are_every_file_but_the_stores() {
        let d = std::env::temp_dir().join(format!("slean-cdn-lake-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let ws = d.join("ws");
        let file = |p: &str| {
            let p = ws.join(p);
            std::fs::create_dir_all(p.parent().unwrap()).unwrap();
            std::fs::write(p, "{}").unwrap();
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
        // (a module named like one of another's files, and what Lake gives `leanir`)
        for f in [
            "lib/lean/A/B.c.olean",
            "lib/lean/A/B.c.trace",
            "ir/A/B.c.c",
            "ir/A/B.irsetup.json",
        ] {
            file(&format!(".lake/build/{f}"));
        }
        file(".lake/packages/dep/.lake/build/lib/lean/D.olean");
        file(".lake/packages/dep/.lake/build/lib/lean/D.trace");
        let modules = ["A.B", "A.«B.c»", "D", "Init"].map(printed);
        let names: Vec<String> = lake_files(&ws, &modules, true)
            .unwrap()
            .into_iter()
            .map(|(n, _)| n)
            .collect();
        assert_eq!(
            names,
            [
                "dep/lib/lean/D.trace",
                "ws/ir/A/B.c",
                "ws/ir/A/B.c.c",
                "ws/ir/A/B.c.hash",
                "ws/lib/lean/A/B.c.trace",
                "ws/lib/lean/A/B.ilean",
                "ws/lib/lean/A/B.olean.hash",
                "ws/lib/lean/A/B.trace",
            ]
        );
        let _ = std::fs::remove_dir_all(d);
    }

    /// spec 035 FR54: the list of what an object is made of has each module's own files, as many as it has, and none of Lake's; it's no other object's.
    #[test]
    fn a_list_has_the_files_of_its_modules() {
        let d = std::env::temp_dir().join(format!("slean-cdn-files-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let lib = d.join("lib/lean");
        for file in [
            "A/B.olean",
            "A/B.olean.server",
            "A/B.olean.private",
            "A/B.ir.sig",
            "A/B.ir",
            "A/B.ilean",
            "A/B.trace",
            "A/B.olean.hash",
            "A/b.c.olean",
            "A/C.ilean",
        ] {
            let at = lib.join(file);
            std::fs::create_dir_all(at.parent().unwrap()).unwrap();
            std::fs::write(at, file).unwrap();
        }
        let oleans = ["A/B.olean", "A/b.c.olean"].map(|f| (&lib, lib.join(f), "p"));
        let list = files_of(&oleans).unwrap();
        let of = |kinds: &[&str], stem: &str| -> Vec<String> {
            kinds.iter().map(|k| format!("{stem}.{k}")).collect()
        };
        let kinds = [
            "ilean",
            "ir",
            "ir.sig",
            "olean",
            "olean.private",
            "olean.server",
        ];
        let expected = [of(&kinds, "A/B"), of(&["olean"], "A/b.c")].concat();
        let read = files::unpacked(&files::packed(list).unwrap()).unwrap();
        for (file, name) in read.iter().zip(&expected) {
            assert_eq!(file.at, format!("p/lib/lean/{name}"));
            assert_eq!(file.size, name.len() as u64);
            assert_eq!(file.digest, slean_base::hash::digest(name.as_bytes()));
        }
        assert_eq!(read.len(), expected.len());
        let holding = |modules: &[&str]| Entry {
            modules: modules.iter().map(|m| m.to_string()).collect(),
            ..entry("p", 'a')
        };
        assert!(are_of(&read, &holding(&["A.B", "A.«b.c»"])));
        for other in [&["A.B"][..], &["A.B", "A.b.c"], &["A.B", "A.«b.c»", "A.C"]] {
            assert!(!are_of(&read, &holding(other)), "{other:?}");
        }
        let _ = std::fs::remove_dir_all(d);
    }

    /// spec 035 FR22: what is published names no path of the machine that packs it, and only modules
    /// that stock Lean compiled are packed for publishing.
    #[test]
    fn what_is_published_is_of_no_machine() {
        let at = Path::new("A.trace");
        let with = |log: &str, inputs: &str| {
            format!("{{\"log\":\n [{log}],\n \"inputs\": [{inputs}],\n \"depHash\": \"1\"}}")
        };
        let trace = |log: &str| with(log, "");
        let command =
            r#"{"message": ".> LEAN_PATH=/h/u/ws /h/u/bin/lean A.lean", "level": "trace"}"#;
        let said = r#"{"message": "said", "level": "info"}"#;
        let same = trace(said);
        let kept = published_trace(at, same.clone().into_bytes(), true).unwrap();
        assert_eq!(kept, same.as_bytes());
        let input = r#"["/h/u/ws/A.lean", "83fa408337e45c25"]"#;
        let both = with(&format!("{command},\n  {said}"), input);
        let cleaned = published_trace(at, both.into_bytes(), true).unwrap();
        let v: serde_json::Value = serde_json::from_slice(&cleaned).unwrap();
        assert_eq!(v["log"].as_array().unwrap().len(), 1);
        assert_eq!(v["depHash"], "1");
        let ws = Path::new("/h/u/ws");
        assert!(names_no_path_of(ws, "p", &cleaned).is_ok());
        assert!(names_no_path_of(ws, "p", command.as_bytes()).is_err());
        let ours = format!("{}{}", slean_base::made::trace_start(), &same[1..]);
        assert!(published_trace(at, ours.clone().into_bytes(), true).is_err());
        assert!(published_trace(at, ours.into_bytes(), false).is_ok());
        let ours = format!(
            "{}{}",
            slean_base::made::trace_start(),
            &trace(command)[1..]
        );
        let cleaned = published_trace(at, ours.into_bytes(), false).unwrap();
        let cleaned = String::from_utf8(cleaned).unwrap();
        assert_eq!(slean_base::made::by(&cleaned), slean_base::made::By::Us);
        assert!(serde_json::from_str::<serde_json::Value>(&cleaned).is_ok());
        assert!(!cleaned.contains("/h/u"));
        assert_eq!(cleaned.matches("\"slean\"").count(), 1);
    }

    /// spec 035 FR15, FR18: a first publish creates the channel's release (never the latest), uploads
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
        // (FR54: the list of what an object was made of comes to one that's there without, once)
        let with = |d: char| {
            let mut e = lean.0.clone();
            let (name, digest) = (e.files_name(), d.to_string().repeat(64));
            e.files = Some(slean_pack::cdn::Asset {
                name,
                size: 1,
                digest,
            });
            (e, lean.1.clone())
        };
        let list = [(lean.0.files_name(), PathBuf::from("/x/lean.files.zst"))];
        let more = plan(&published, &ch, &[with('e')], &list).unwrap();
        let [Action::Upload { name, .. }, Action::UploadIndex { json }] = &more[..] else {
            panic!("{more:?}")
        };
        assert_eq!(*name, format!("{}.files.zst", "a".repeat(64)));
        let listed: Index = serde_json::from_str(json).unwrap();
        assert_eq!(listed.objects, [with('e').0]);
        let published = Remote {
            release: true,
            assets: [
                lean.0.file_name(),
                lean.0.files_name(),
                "index.json".to_string(),
            ]
            .into(),
            index: Some(listed),
        };
        for same in [lean.clone(), with('e')] {
            assert_eq!(plan(&published, &ch, &[same], &list).unwrap(), []);
        }
        assert!(plan(&published, &ch, &[with('f')], &list).is_err());
        let other = Channel {
            lean_githash: "0".repeat(40),
            ..ch.clone()
        };
        assert!(plan(&published, &other, &[lean], &[]).is_err());
    }
}
