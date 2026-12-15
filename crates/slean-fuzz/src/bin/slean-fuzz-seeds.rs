//! `slean-fuzz-seeds <Lean v4.36.0 sysroot> <dir>`: writes the seeds of every target to
//! `<dir>/<target>/<n>`, the corpus `fuzz/`'s cargo-fuzz targets start from (spec 003 FR18).

#![forbid(unsafe_code)]

use slean_fuzz::seeds;
use std::path::{Path, PathBuf};

fn write(dir: &Path, target: &str, seeds: &[Vec<u8>]) -> Result<(), String> {
    let d = dir.join(target);
    std::fs::create_dir_all(&d).map_err(|e| format!("{}: {e}", d.display()))?;
    for (i, s) in seeds.iter().enumerate() {
        std::fs::write(d.join(i.to_string()), s).map_err(|e| e.to_string())?;
    }
    println!("{target}: {} seeds", seeds.len());
    Ok(())
}

fn main() -> Result<(), String> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [sysroot, dir] = args.as_slice() else {
        return Err("usage: slean-fuzz-seeds <Lean v4.36.0 sysroot> <dir>".into());
    };
    let (sysroot, dir) = (PathBuf::from(sysroot), PathBuf::from(dir));
    let scratch = std::env::temp_dir().join(format!("slean-fuzz-seeds-{}", std::process::id()));
    let modules = seeds::compile(&sysroot, &scratch.join("modules"))?;
    let lib = sysroot.join("lib/lean");
    let oleans = seeds::oleans(&modules, &lib)?;
    write(&dir, "olean_region", &oleans)?;
    write(&dir, "olean_decode", &oleans)?;
    write(
        &dir,
        "regions_archive",
        &seeds::archives(&modules, &lib, &scratch)?,
    )?;
    write(&dir, "store", &seeds::stores(&modules)?)?;
    write(&dir, "database", &seeds::databases(&modules)?)?;
    write(&dir, "image_section", &seeds::image_sections(&oleans))?;
    write(&dir, "image_sealed", &seeds::image_trailers(&oleans).1)?;
    write(&dir, "json", &seeds::json())?;
    write(&dir, "repl", &seeds::repl())?;
    write(&dir, "lsp", &seeds::lsp())?;
    let _ = std::fs::remove_dir_all(&scratch);
    Ok(())
}
