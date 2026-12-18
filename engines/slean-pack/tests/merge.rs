//! A package pack of the Lean toolchain's own module packs (`LEAN_SYSROOT`, else `lean` on
//! PATH): each module's files come back from it.

use slean_olean::image::Image;
use slean_pack::raw::Pack;
use slean_pack::terms::TermTables;
use slean_pack::{adapter, merge};
use std::path::{Path, PathBuf};
use std::sync::Arc;

fn lib_lean() -> PathBuf {
    let root = match std::env::var_os("LEAN_SYSROOT") {
        Some(p) => PathBuf::from(p),
        None => {
            let out = std::process::Command::new("lean")
                .arg("--print-prefix")
                .output()
                .expect("Lean toolchain not found: set LEAN_SYSROOT or put `lean` on PATH");
            PathBuf::from(String::from_utf8(out.stdout).unwrap().trim())
        }
    };
    root.join("lib").join("lean")
}

/// The module pack of `name` from the toolchain's files.
fn module_pack(lib: &Path, name: &str) -> Pack {
    let olean = lib.join(name.replace('.', "/")).with_extension("olean");
    let img = Image::open_module(&olean).unwrap();
    let sig = olean.with_extension("ir.sig");
    let ir = sig.exists().then(|| {
        let irf = olean.with_extension("ir");
        let chain = if irf.exists() {
            vec![sig.clone(), irf]
        } else {
            vec![sig.clone()]
        };
        Image::open_chain(&chain).unwrap()
    });
    let bytes = adapter::module_pack(name, &img, ir.as_ref(), Vec::new()).unwrap();
    Pack::open(Arc::new(bytes)).unwrap()
}

/// spec 017 FR53: a package pack of module packs gives back each module's own files, in order
/// and byte for byte, whatever the modules' order, and holds a term two modules share once. A
/// module's free variables are names, mapped like every other name (Init.Coe after
/// Init.Prelude grew an `fvar HAnd` when they were not).
#[test]
fn a_package_pack_gives_back_its_modules_files() {
    let lib = lib_lean();
    for names in [
        &["Init.Prelude", "Init.Coe", "Init.Notation", "Init.Core"][..],
        &["Init.Coe", "Init.Prelude"],
    ] {
        let packs: Vec<Pack> = names.iter().map(|n| module_pack(&lib, n)).collect();
        let mut want = Vec::new();
        for p in &packs {
            want.extend(adapter::module_files(p).unwrap());
        }
        let refs: Vec<&Pack> = packs.iter().collect();
        let pkg = Pack::open(Arc::new(merge::package(&refs).unwrap())).unwrap();
        assert_eq!(pkg.profile, slean_pack::format::Profile::Package as u8);
        let back = adapter::module_files(&pkg).unwrap();
        assert_eq!(back.len(), want.len());
        for (i, ((pa, a), (pb, b))) in back.iter().zip(&want).enumerate() {
            // The same part (its ids are the package's).
            assert_eq!(
                (pa.level, pa.base_addr, &pa.githash, pa.is_module),
                (pb.level, pb.base_addr, &pb.githash, pb.is_module),
                "{names:?}: part {i}"
            );
            assert!(a == b, "{names:?}: part {i}'s file differs");
        }
        // A term the modules share is one row: fewer names than the module packs hold together.
        let n = |p: &Pack| TermTables::of(p).unwrap().n_names;
        assert!(n(&pkg) < packs.iter().map(n).sum::<u32>());
    }
}
