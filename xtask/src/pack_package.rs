//! `cargo xtask pack-package` (spec 017 FR53, DEC-15): the modules that a package has built, as one library's file.
use slean_pack::raw::{Pack, is_pack};
use std::path::{Path, PathBuf};
use std::time::Instant;

pub const USAGE: &str = "  pack-package BUILD PACKAGE OUT
      spec 017 FR53, DEC-15: the modules that the package PACKAGE (Lake's name of it) has built in BUILD (its `.lake/build`), as one library's file with what Lake wrote for them,
      written to OUT: what the CDN has of a package, and an install puts there as `lib/lean/cdn.package.slean`.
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

/// spec 035 FR22, FR23: the modules that the package `pkg` has built in `build`, by the paths of their own packs, and the file that these make in one, with what Lake wrote for them.
fn library_of(build: &Path, pkg: &str) -> Result<(Vec<PathBuf>, Vec<u8>), String> {
    let at = |p: &Path, e: &dyn std::fmt::Display| format!("{}: {e}", p.display());
    let mut paths = Vec::new();
    module_packs(&build.join("lib/lean"), &mut paths)?;
    let (mut packs, mut files) = (Vec::new(), Vec::new());
    for p in &paths {
        let bytes = std::fs::read(p).map_err(|e| at(p, &e))?;
        packs.push(Pack::of_bytes(bytes).map_err(|e| at(p, &e))?);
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
    let modules = packs.into_iter().map(|p| (pkg, p));
    let made = slean_pack::cdn::object::make(modules, files).map_err(|e| at(build, &e))?;
    Ok((paths, made))
}

/// The modules that the package `pkg` has built in `build`, as they come from the CDN: in one file, `lib/lean/cdn.package.slean`, and none of their own.
pub fn gather(build: &Path, pkg: &str) -> Result<(), String> {
    let at = |p: &Path, e: &dyn std::fmt::Display| format!("{}: {e}", p.display());
    let (own, made) = library_of(build, pkg)?;
    let to = build
        .join("lib/lean")
        .join(slean_pack::cdn::install::PACK_FILE);
    std::fs::write(&to, made).map_err(|e| at(&to, &e))?;
    for p in &own {
        std::fs::remove_file(p).map_err(|e| at(p, &e))?;
    }
    Ok(())
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args: Vec<String> = args.collect();
    let [build, package, to] = &args[..] else {
        return Err(format!("pack-package: BUILD, PACKAGE and OUT\n{USAGE}"));
    };
    let begun = Instant::now();
    let (own, made) = library_of(Path::new(build), package)?;
    std::fs::write(to, &made).map_err(|e| format!("{to}: {e}"))?;
    println!(
        "pack-package: {} modules of {package} in one file of {:.1} MB, in {:.1} s",
        own.len(),
        made.len() as f64 / 1e6,
        begun.elapsed().as_secs_f64()
    );
    Ok(())
}
