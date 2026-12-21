//! spec 015 FR4, FR37: the modules of a package with IR to compile. The module is included on its
//! own (std and slean-pack), so this test needs no Lean runtime.

#[path = "../src/aot_scan.rs"]
mod aot_scan;

use std::path::PathBuf;

/// spec 015 FR4, FR37: a workspace slean's `lake build` built holds module packs only (no
/// `.olean`, no `.ir`); each is a module with IR to compile, under the `.olean` path its
/// imports report. Before, the background update found "no package module with IR to
/// compile" in such a workspace (FLT over Mathlib, Dec 18) and no library was ever built.
#[test]
fn module_packs_hold_their_modules_ir() {
    let lib = std::env::temp_dir().join(format!("slean-aot-scan-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&lib);
    std::fs::create_dir_all(lib.join("Pkg")).unwrap();
    let mut pack = slean_pack::format::MAGIC.to_vec();
    pack.extend_from_slice(&[
        0,
        0,
        0,
        0,
        slean_pack::format::Profile::Module as u8,
        0,
        0,
        0,
    ]);
    let mut package = pack.clone();
    package[12] = slean_pack::format::Profile::Package as u8;
    std::fs::write(lib.join("Pkg/A.ir"), b"ir").unwrap();
    std::fs::write(lib.join("Pkg/A.olean"), b"olean").unwrap();
    std::fs::write(lib.join("Pkg/A.slean"), &pack).unwrap();
    std::fs::write(lib.join("Pkg/B.olean"), b"olean").unwrap();
    std::fs::write(lib.join("Pkg/B.slean"), &pack).unwrap();
    std::fs::write(lib.join("Pkg/C.slean"), &pack).unwrap();
    std::fs::write(lib.join("Pkg/D.slean"), &package).unwrap();
    std::fs::write(lib.join("Pkg/E.slean"), b"not a pack, long enough").unwrap();
    let found = aot_scan::module_ir_files(&lib);
    let mut got: Vec<(String, PathBuf)> = found.into_iter().collect();
    got.sort();
    assert_eq!(
        got,
        vec![
            ("Pkg/A".to_string(), lib.join("Pkg/A.ir")),
            ("Pkg/B".to_string(), lib.join("Pkg/B.olean")),
            ("Pkg/C".to_string(), lib.join("Pkg/C.olean")),
        ]
    );
    let _ = std::fs::remove_dir_all(&lib);
}

/// Minimal `ModuleData` (Lean v4.36: imports, constNames, constants, extraConstNames, entries,
/// then `isModule`).
struct EmptyModule;

impl slean_olean::writer::ObjGraph for EmptyModule {
    type Id = usize;
    fn node(&self, id: usize) -> slean_olean::Result<slean_olean::writer::Node<'_, usize>> {
        use slean_olean::writer::{Child, Node};
        Ok(match id {
            0 => Node::Ctor {
                tag: 0,
                fields: vec![Child::Obj(1); 5],
                scalars: &[0; 8],
            },
            _ => Node::Array(vec![]),
        })
    }
}

/// A module pack (`lean -o`) of an empty module named `dotted`.
fn module_pack(dotted: &str) -> Vec<u8> {
    let bytes = slean_olean::writer::Compactor::new(0x1000_0000)
        .write_part(
            &EmptyModule,
            slean_olean::writer::Child::Obj(0),
            "4.36.0",
            &format!("{:040x}", 1),
            slean_olean::header::FLAG_GMP,
            2,
        )
        .unwrap();
    let img = slean_olean::image::Image::from_parts(vec![
        slean_olean::image::Part::from_vec(PathBuf::from(format!("{dotted}.olean")), bytes)
            .unwrap(),
    ])
    .unwrap();
    slean_pack::adapter::module_pack(dotted, &img, None, Vec::new()).unwrap()
}

/// spec 015 FR4, FR37, spec 017 DEC-13: once a build compacts a package's module packs into its
/// `<Pkg>.package.slean` (every package past 64 modules: Mathlib, Batteries, Aesop), each module
/// it holds is still a module with IR to compile, beside the module packs written since. Before,
/// the scan skipped package packs: after its first build, Mathlib's library update saw none of
/// Mathlib's modules ("222 modules ... up to date") and its library was never rebuilt.
#[test]
fn a_package_packs_modules_hold_their_ir() {
    let lib = std::env::temp_dir().join(format!("slean-aot-scan-pkg-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&lib);
    std::fs::create_dir_all(&lib).unwrap();
    let a = slean_pack::raw::Pack::open(std::sync::Arc::new(module_pack("Pkg.A"))).unwrap();
    let b = slean_pack::raw::Pack::open(std::sync::Arc::new(module_pack("Pkg.Sub.B"))).unwrap();
    let stats = slean_pack::local_pack::compact_package(
        &lib,
        "Pkg",
        &[&a, &b],
        &slean_pack::lake_traces::Records::new(),
    )
    .unwrap();
    assert!(stats.pack_path.is_file());
    // A module written since the compaction, as its own module pack.
    std::fs::create_dir_all(lib.join("Pkg")).unwrap();
    std::fs::write(lib.join("Pkg/C.slean"), module_pack("Pkg.C")).unwrap();
    let found = aot_scan::module_ir_files(&lib);
    let mut got: Vec<(String, PathBuf)> = found.into_iter().collect();
    got.sort();
    assert_eq!(
        got,
        vec![
            ("Pkg/A".to_string(), lib.join("Pkg/A.olean")),
            ("Pkg/C".to_string(), lib.join("Pkg/C.olean")),
            ("Pkg/Sub/B".to_string(), lib.join("Pkg/Sub/B.olean")),
        ]
    );
    let _ = std::fs::remove_dir_all(&lib);
}
