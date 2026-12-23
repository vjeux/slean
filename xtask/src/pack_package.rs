//! `cargo xtask pack-package` (spec 017 FR53, FR52): a tree of module packs as one package pack,
//! and its compact encoding, for releases and the CDN.
use slean_pack::raw::{Pack, is_pack};
use slean_pack::{compact, merge};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::Instant;

pub const USAGE: &str = "  pack-package FROM OUT [--compact COMPACT]
      spec 017 FR53: the package pack of every module pack under FROM (the `.slean` files `lean -o`
      or `pack-convert` writes), in module path order, written to OUT; with --compact, its compact
      encoding too (FR52: zstd streams of its structural fields), checked to decode back to OUT
      byte for byte.
";

/// The module packs under `dir` (files that start as a pack does), in path order.
fn module_packs(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    let rd = std::fs::read_dir(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let mut entries: Vec<PathBuf> = rd.flatten().map(|e| e.path()).collect();
    entries.sort();
    for p in entries {
        if p.is_dir() {
            module_packs(&p, out)?;
        } else if p.extension().is_some_and(|e| e == "slean") {
            let head = std::fs::read(&p).map_err(|e| format!("{}: {e}", p.display()))?;
            if is_pack(&head) {
                out.push(p);
            }
        }
    }
    Ok(())
}

/// spec 035 FR22, FR23: the modules that the package `pkg` has built in `build`, as they come from the CDN:
/// their own packs in one, `lib/lean/cdn.package.slean`, with what Lake wrote for them, and none of their own.
pub fn gather(build: &Path, pkg: &str) -> Result<(), String> {
    let lib = build.join("lib/lean");
    let at = |p: &Path, e: &dyn std::fmt::Display| format!("{}: {e}", p.display());
    let mut paths = Vec::new();
    module_packs(&lib, &mut paths)?;
    let (mut packs, mut files) = (Vec::new(), Vec::new());
    for p in &paths {
        let bytes = std::fs::read(p).map_err(|e| at(p, &e))?;
        packs.push(Pack::open(Arc::new(bytes)).map_err(|e| at(p, &e))?);
        let records = slean_pack::lake_traces::read_pack(p).unwrap_or_default();
        files.extend(
            records
                .into_iter()
                .map(|(k, r)| (format!("{pkg}/{k}"), r.data)),
        );
        let ilean = p.with_extension("ilean");
        if let (Some(json), Ok(rel)) = (slean_pack::ilean::get(&ilean), ilean.strip_prefix(build)) {
            files.push((format!("{pkg}/{}", rel.display()), json));
        }
    }
    let to = lib.join(slean_pack::cdn::install::PACK_FILE);
    let raw = merge::package(&packs.iter().collect::<Vec<_>>()).map_err(|e| at(&to, &e))?;
    let raw = slean_pack::cdn::install::with_lake_files(&raw, files).map_err(|e| at(&to, &e))?;
    std::fs::write(&to, raw).map_err(|e| at(&to, &e))?;
    drop(packs);
    for p in &paths {
        std::fs::remove_file(p).map_err(|e| at(p, &e))?;
    }
    Ok(())
}

pub fn run(mut args: impl Iterator<Item = String>) -> Result<(), String> {
    let (mut from, mut to, mut compact_to) = (None, None, None);
    while let Some(a) = args.next() {
        match a.as_str() {
            "--compact" => compact_to = args.next().map(PathBuf::from),
            _ if from.is_none() => from = Some(PathBuf::from(a)),
            _ if to.is_none() => to = Some(PathBuf::from(a)),
            _ => return Err(format!("pack-package: unknown argument {a}\n{USAGE}")),
        }
    }
    let (Some(from), Some(to)) = (from, to) else {
        return Err(format!("pack-package: FROM and OUT\n{USAGE}"));
    };
    let mut paths = Vec::new();
    module_packs(&from, &mut paths)?;
    let mut packs = Vec::with_capacity(paths.len());
    let mut module_bytes = 0u64;
    for p in &paths {
        let b = std::fs::read(p).map_err(|e| format!("{}: {e}", p.display()))?;
        module_bytes += b.len() as u64;
        packs.push(Pack::open(Arc::new(b)).map_err(|e| format!("{}: {e}", p.display()))?);
    }
    let refs: Vec<&Pack> = packs.iter().collect();
    let t = Instant::now();
    let pkg = merge::package(&refs).map_err(|e| format!("pack-package: {e}"))?;
    let t_merge = t.elapsed();
    drop(refs);
    drop(packs);
    std::fs::write(&to, &pkg).map_err(|e| format!("{}: {e}", to.display()))?;
    println!(
        "pack-package: {} module packs, {:.1} MB, as a {:.1} MB package pack in {:.1} s",
        paths.len(),
        module_bytes as f64 / 1e6,
        pkg.len() as f64 / 1e6,
        t_merge.as_secs_f64()
    );
    if let Some(c) = compact_to {
        let t = Instant::now();
        let raw = Pack::open(Arc::new(pkg)).map_err(|e| format!("pack-package: {e}"))?;
        let bytes = compact::encode(&raw, compact::RELEASE_LEVEL)
            .map_err(|e| format!("pack-package: {e}"))?;
        std::fs::write(&c, &bytes).map_err(|e| format!("{}: {e}", c.display()))?;
        println!(
            "pack-package: compact {:.1} MB (zstd {}), encoded and checked in {:.1} s",
            bytes.len() as f64 / 1e6,
            compact::RELEASE_LEVEL,
            t.elapsed().as_secs_f64()
        );
    }
    Ok(())
}

pub const UNPACK_USAGE: &str = "  pack-unpack COMPACT OUT
      spec 017 FR52: the raw pack a compact pack encodes (its derived fields recomputed, its content
      id checked), written to OUT.
";

pub fn unpack(mut args: impl Iterator<Item = String>) -> Result<(), String> {
    let (Some(from), Some(to)) = (
        args.next().map(PathBuf::from),
        args.next().map(PathBuf::from),
    ) else {
        return Err(format!("pack-unpack: COMPACT and OUT\n{UNPACK_USAGE}"));
    };
    let bytes = std::fs::read(&from).map_err(|e| format!("{}: {e}", from.display()))?;
    let t = Instant::now();
    let len = bytes.len();
    let raw = compact::decode_owned(bytes).map_err(|e| format!("{}: {e}", from.display()))?;
    let took = t.elapsed();
    std::fs::write(&to, &raw).map_err(|e| format!("{}: {e}", to.display()))?;
    println!(
        "pack-unpack: {:.1} MB into {:.1} MB in {:.2} s",
        len as f64 / 1e6,
        raw.len() as f64 / 1e6,
        took.as_secs_f64()
    );
    Ok(())
}
