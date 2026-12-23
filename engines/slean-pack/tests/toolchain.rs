//! The stock adapter on the Lean toolchain's own module files (`LEAN_SYSROOT`, else `lean` on
//! PATH): a module's files become a module pack and come back byte for byte.

use slean_olean::image::Image;
use slean_pack::adapter;
use slean_pack::raw::Pack;
use std::path::PathBuf;
use std::sync::Arc;

fn lib_lean() -> PathBuf {
    let stock = slean_test_env::stock_toolchain().unwrap_or_else(|e| panic!("{e}"));
    stock.join("lib/lean")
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

/// spec 017 FR46: a module's code alone, as `leanir` writes it: its `.ir` is a pack that gives back both files that Lean
/// writes, byte for byte, its `.ir.sig` one that gives back the first. Who reads the file at its path is given the bytes
/// of Lean's.
#[test]
fn a_modules_code_alone_gives_back_its_files() {
    let expr = lib_lean().join("Lean/Expr.olean");
    let of_lean = ["ir.sig", "ir"].map(|x| expr.with_extension(x));
    let dir = std::env::temp_dir().join(format!("slean-pack-code-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    for n in 1..=of_lean.len() {
        let img = Image::open_chain(&of_lean[..n]).unwrap();
        let pack = adapter::code_pack("Lean.Expr", &img).unwrap();
        assert!(adapter::code_pack("Lean.Expr", &img).unwrap() == pack);
        let lean = slean_olean::writer::recompact_with(&img, true).unwrap();
        let back = adapter::module_files(&Pack::open(Arc::new(pack.clone())).unwrap()).unwrap();
        assert!(back.iter().map(|(_, b)| b).eq(&lean), "{n} parts");
        let at = dir.join(of_lean[n - 1].file_name().unwrap());
        std::fs::write(&at, pack).unwrap();
        assert!(adapter::holds_code(&at) && !adapter::holds_code(&of_lean[n - 1]));
        assert!(adapter::held_part_file(&at).as_ref() == lean.last());
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 017 FR54: a module part file a pack holds and the file system does not is
/// identified by the pack, nothing decoded: a module pack by its content id, a package pack by its
/// content id and the module's row; another pack (a module rebuilt) gives another identity, and a
/// module no pack holds none.
#[test]
fn held_parts_are_identified_by_their_pack() {
    let lib = lib_lean();
    let tmp = std::env::temp_dir().join(format!("slean-pack-identity-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    let own = tmp.join("own");
    std::fs::create_dir_all(own.join("Init")).unwrap();
    let pack_of = |m: &str| {
        let img = Image::open_module(&lib.join(format!("{m}.olean"))).unwrap();
        adapter::module_pack(&m.replace('/', "."), &img, None, Vec::new()).unwrap()
    };
    let hex = |p: &Pack| -> String {
        p.content_id[..16]
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect()
    };
    let coe = pack_of("Init/Coe");
    let coe_id = hex(&Pack::open(Arc::new(coe.clone())).unwrap());
    std::fs::write(own.join("Init/Coe.slean"), &coe).unwrap();
    assert_eq!(
        adapter::held_part_identity(&own.join("Init/Coe.ir")).as_deref(),
        Some(coe_id.as_str())
    );
    let core = pack_of("Init/Core");
    std::fs::write(own.join("Init/Coe.slean"), &core).unwrap();
    assert_ne!(
        adapter::held_part_identity(&own.join("Init/Coe.olean")).as_deref(),
        Some(coe_id.as_str()),
        "another pack"
    );
    // A package pack of the directory: the module's row in it.
    let pkg = tmp.join("pkg");
    std::fs::create_dir_all(&pkg).unwrap();
    let packs: Vec<Pack> = [coe, core]
        .into_iter()
        .map(|b| Pack::open(Arc::new(b)).unwrap())
        .collect();
    let refs: Vec<&Pack> = packs.iter().collect();
    let merged = slean_pack::merge::package(&refs).unwrap();
    let merged_id = hex(&Pack::open(Arc::new(merged.clone())).unwrap());
    std::fs::write(pkg.join("pkg.slean"), &merged).unwrap();
    assert_eq!(
        adapter::held_part_identity(&pkg.join("Init/Core.ir")),
        Some(format!("{merged_id}:1"))
    );
    assert_eq!(
        adapter::held_part_identity(&pkg.join("Init/Prelude.ir")),
        None
    );
    let _ = std::fs::remove_dir_all(&tmp);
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
