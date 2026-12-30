//! `slean-fuzz-seeds <stock Lean's sysroot> <dir>`: writes the seeds of every target to
//! `<dir>/<target>/<n>`, the corpus `fuzz/`'s cargo-fuzz targets start from (spec 003 FR18).
//!
//! It's an example, so that it has the runtime which the tests have, and `cargo test` builds it. (As a program of the crate's own it linked no more, and nobody knew.)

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
        return Err("usage: slean-fuzz-seeds <stock Lean's sysroot> <dir>".into());
    };
    let (sysroot, dir) = (PathBuf::from(sysroot), PathBuf::from(dir));
    let scratch = std::env::temp_dir().join(format!("slean-fuzz-seeds-{}", std::process::id()));
    let modules = seeds::compile(&sysroot, &scratch.join("modules"))?;
    let lib = sysroot.join("lib/lean");
    let oleans = seeds::oleans(&modules, &lib)?;
    write(&dir, "olean_region", &oleans)?;
    write(&dir, "olean_decode", &oleans)?;
    write(&dir, "slean_pack", &seeds::packs(&modules)?)?;
    write(&dir, "json", &seeds::json())?;
    write(&dir, "repl", &seeds::repl())?;
    write(&dir, "lsp", &seeds::lsp())?;
    let _ = std::fs::remove_dir_all(&scratch);
    Ok(())
}
