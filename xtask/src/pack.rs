//! `cargo xtask pack-convert` (spec 017 DEC-9): a `lib/lean` tree's modules as module packs, for
//! the benchmark of every use case and for toolchains read from packs.

use rayon::prelude::*;
use slean_olean::image::Image;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};

pub const USAGE: &str = "  pack-convert FROM TO [--check]
      spec 017 DEC-9: every module of the `lib/lean` tree FROM (its `.olean`, with its other data
      parts and its `.ir.sig` and `.ir`) as one module pack TO/<module path>.slean, every other
      file of FROM (`.ilean`, ...) copied; with --check, each pack's files are written back and
      compared with FROM's, equal bignums shared (slean-pack's stock adapter, spec 017 FR50).
";

/// The `.olean` files of `dir` and the files that are not module parts.
fn modules(dir: &Path, out: &mut Vec<PathBuf>, others: &mut Vec<PathBuf>) {
    let Ok(rd) = std::fs::read_dir(dir) else {
        return;
    };
    let mut entries: Vec<_> = rd.flatten().map(|e| e.path()).collect();
    entries.sort();
    for p in entries {
        let name = p.file_name().and_then(|n| n.to_str()).unwrap_or("");
        if p.is_dir() {
            modules(&p, out, others);
        } else if name.ends_with(".olean") {
            out.push(p);
        } else if ![".olean.server", ".olean.private", ".ir", ".ir.sig"]
            .iter()
            .any(|s| name.ends_with(s))
        {
            others.push(p);
        }
    }
}

/// The module files of the module whose `.olean` is `olean`: its data parts, and its IR parts, if it has any.
fn images_of(olean: &Path) -> Result<(Image, Option<Image>), String> {
    let at = |e: &dyn std::fmt::Display| format!("{}: {e}", olean.display());
    let img = Image::open_module(olean).map_err(|e| at(&e))?;
    let sig = olean.with_extension("ir.sig");
    let ir = if sig.exists() {
        let irf = olean.with_extension("ir");
        let chain = if irf.exists() {
            vec![sig, irf]
        } else {
            vec![sig]
        };
        Some(Image::open_chain(&chain).map_err(|e| at(&e))?)
    } else {
        None
    };
    Ok((img, ir))
}

/// Those files as a pack gives them back: written once more by the same writer, equal big numbers shared.
fn written_again(img: &Image, ir: Option<&Image>) -> slean_olean::Result<Vec<Vec<u8>>> {
    let mut files = slean_olean::writer::recompact_with(img, true)?;
    if let Some(ir) = ir {
        files.extend(slean_olean::writer::recompact_with(ir, true)?);
    }
    Ok(files)
}

/// The files of the module whose `.olean` is `olean`, official Lean's, as a pack of them gives them back.
pub(crate) fn files_of_stock(olean: &Path) -> Result<Vec<Vec<u8>>, String> {
    let (img, ir) = images_of(olean)?;
    written_again(&img, ir.as_ref()).map_err(|e| format!("{}: {e}", olean.display()))
}

/// The module pack of the module whose `.olean` is `olean` (and its module files' size); with
/// `check`, its files must come back from it.
pub(crate) fn convert_one(
    from: &Path,
    olean: &Path,
    check: bool,
) -> Result<(Vec<u8>, u64), String> {
    let at = |e: &dyn std::fmt::Display| format!("{}: {e}", olean.display());
    let file = olean.strip_prefix(from).unwrap_or(olean);
    let name = slean_base::modname::of_path(&file.with_extension(""));
    let name = name.ok_or_else(|| at(&"no module's file"))?;
    let (img, ir) = images_of(olean)?;
    let mut size: u64 = img.parts().iter().map(|p| p.len() as u64).sum();
    if let Some(ir) = &ir {
        size += ir.parts().iter().map(|p| p.len() as u64).sum::<u64>();
    }
    let pack = slean_pack::adapter::module_pack(&name, &img, ir.as_ref(), Vec::new())
        .map_err(|e| at(&e))?;
    if check {
        let want = written_again(&img, ir.as_ref()).map_err(|e| at(&e))?;
        let p = slean_pack::raw::Pack::of_bytes(pack.clone()).map_err(|e| at(&e))?;
        let back = slean_pack::adapter::module_files(&p).map_err(|e| at(&e))?;
        if back.len() != want.len() || back.iter().zip(&want).any(|((_, b), w)| b != w) {
            return Err(at(&"its files do not come back from its pack"));
        }
    }
    Ok((pack, size))
}

pub fn convert(mut args: impl Iterator<Item = String>) -> Result<(), String> {
    let (mut from, mut to, mut check) = (None, None, false);
    while let Some(a) = args.next() {
        match a.as_str() {
            "--check" => check = true,
            _ if from.is_none() => from = Some(PathBuf::from(a)),
            _ if to.is_none() => to = Some(PathBuf::from(a)),
            _ => return Err(format!("pack-convert: unknown argument {a}\n{USAGE}")),
        }
    }
    let (Some(from), Some(to)) = (from, to) else {
        return Err(format!("pack-convert: FROM and TO\n{USAGE}"));
    };
    let (mut oleans, mut others) = (Vec::new(), Vec::new());
    modules(&from, &mut oleans, &mut others);
    let t = std::time::Instant::now();
    let (files, packed) = (AtomicU64::new(0), AtomicU64::new(0));
    let failed = AtomicUsize::new(0);
    oleans.par_iter().for_each(|olean| {
        let rel = olean.strip_prefix(&from).unwrap_or(olean);
        let dest = to.join(rel).with_extension("slean");
        let r = convert_one(&from, olean, check).and_then(|(pack, size)| {
            if let Some(d) = dest.parent() {
                std::fs::create_dir_all(d).map_err(|e| format!("{}: {e}", d.display()))?;
            }
            std::fs::write(&dest, &pack).map_err(|e| format!("{}: {e}", dest.display()))?;
            files.fetch_add(size, Ordering::Relaxed);
            packed.fetch_add(pack.len() as u64, Ordering::Relaxed);
            Ok(())
        });
        if let Err(e) = r {
            eprintln!("pack-convert: {e}");
            failed.fetch_add(1, Ordering::Relaxed);
        }
    });
    for o in &others {
        let dest = to.join(o.strip_prefix(&from).unwrap_or(o));
        if let Some(d) = dest.parent() {
            std::fs::create_dir_all(d).map_err(|e| format!("{}: {e}", d.display()))?;
        }
        // A link stays a link (a toolchain's libraries are links into the release it came from).
        match std::fs::read_link(o) {
            #[cfg(unix)]
            Ok(target) => {
                let _ = std::fs::remove_file(&dest);
                std::os::unix::fs::symlink(target, &dest)
                    .map_err(|e| format!("{}: {e}", dest.display()))?;
            }
            _ => {
                std::fs::copy(o, &dest).map_err(|e| format!("{}: {e}", dest.display()))?;
            }
        }
    }
    let failed = failed.into_inner();
    println!(
        "pack-convert: {} modules ({failed} failed{}), {:.1} MB of module files as {:.1} MB of packs, {} other files copied, in {:.1} s",
        oleans.len(),
        if check { ", each checked" } else { "" },
        files.into_inner() as f64 / 1e6,
        packed.into_inner() as f64 / 1e6,
        others.len(),
        t.elapsed().as_secs_f64()
    );
    if failed == 0 {
        Ok(())
    } else {
        Err(format!("pack-convert: {failed} modules failed"))
    }
}
