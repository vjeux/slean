//! The stock adapter on the Lean toolchain's own module files (`LEAN_SYSROOT`, else `lean` on
//! PATH): a module's files become a module pack and come back byte for byte.

use slean_olean::image::Image;
use slean_pack::adapter;
use slean_pack::raw::Pack;
use std::path::PathBuf;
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
    let lib = root.join("lib").join("lean");
    assert!(
        lib.join("Init.olean").is_file(),
        "no Init.olean in {}",
        lib.display()
    );
    lib
}

/// spec 017 FR50: a module's files (its data parts and its IR parts) through a module pack and
/// back are the files Lean writes, part for part, byte for byte; equal bignums are written once
/// (`recompact_with(.., true)`: a pack's terms are hash-consed, so it cannot keep which bignums
/// were distinct heap objects). Init.Prelude and Init.GrindInstances.Ring.UInt hold equal bignums;
/// Lean.Elab.Term is in the module system with its three data levels; Lean.Expr's entries hold
/// expressions the adapter types.
#[test]
fn module_packs_give_back_the_module_files() {
    let lib = lib_lean();
    for m in [
        "Init/Prelude",
        "Init/Core",
        "Init/GrindInstances/Ring/UInt",
        "Lean/Expr",
        "Lean/Elab/Term",
    ] {
        let olean = lib.join(format!("{m}.olean"));
        let img = Image::open_module(&olean).unwrap();
        let sig = olean.with_extension("ir.sig");
        let ir = sig
            .exists()
            .then(|| Image::open_chain(&[sig.clone(), olean.with_extension("ir")]).unwrap());
        let name = m.replace('/', ".");
        let pack = adapter::module_pack(&name, &img, ir.as_ref(), Vec::new()).unwrap();
        let mut reference = slean_olean::writer::recompact_with(&img, true).unwrap();
        if let Some(ir) = &ir {
            reference.extend(slean_olean::writer::recompact_with(ir, true).unwrap());
        }
        let p = Pack::open(Arc::new(pack.clone())).unwrap();
        let back = adapter::module_files(&p).unwrap();
        assert_eq!(back.len(), reference.len(), "{m}: parts");
        for ((info, b), r) in back.iter().zip(&reference) {
            assert!(b == r, "{m}: part of level {} differs", info.level);
        }
        // Its identity: the module's name and the pack's content id.
        let (n, id) = adapter::module_identity(&p).unwrap();
        assert_eq!(n, name);
        assert_eq!(&id[..], &p.content_id[..16]);
        // The same files give the same pack, byte for byte.
        assert!(
            adapter::module_pack(&name, &img, ir.as_ref(), Vec::new()).unwrap() == pack,
            "{m}: a second write differs"
        );
    }
}

/// spec 017 FR51: every row of a module pack is read with its references checked, and its term
/// tables thaw into a store with the same ids.
#[test]
fn a_module_packs_rows_check_and_thaw() {
    let lib = lib_lean();
    let img = Image::open_module(&lib.join("Init/Core.olean")).unwrap();
    let pack = adapter::module_pack("Init.Core", &img, None, Vec::new()).unwrap();
    let p = Pack::open(Arc::new(pack)).unwrap();
    let v = p.values().unwrap();
    for id in 0..v.len() {
        for r in v.get(id).unwrap().fields() {
            r.unwrap();
        }
    }
    let tt = slean_pack::terms::TermTables::of(&p).unwrap();
    for e in 0..tt.n_exprs {
        tt.expr(e).unwrap();
    }
    let store = slean_term::Store::new();
    tt.thaw(&mut store.builder()).unwrap();
}
