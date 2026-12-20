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
