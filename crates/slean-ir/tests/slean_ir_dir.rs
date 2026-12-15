//! spec 002 FR30: the IR of modules slean holds as `.slean` files (no `.ir` on disk), for
//! compiling a library built by slean itself (`xtask bootstrap`'s cold tail).

use slean_ir::abi;
use slean_ir::jit::shim;

/// spec 002 FR30: a module held as its own `.slean` (no `.olean`, no `.ir` beside it) has its
/// `.ir` and `.ir.sig` written byte for byte into the IR directory, once; a module held nowhere is
/// an error.
#[test]
fn slean_files_give_their_ir() {
    let tc = abi::toolchain_dir().expect("Lean v4.36.0 toolchain");
    let stock = tc.join("lib/lean");
    let tmp = std::env::temp_dir().join(format!("slean-ir-dir-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    let lib = tmp.join("lib");
    std::fs::create_dir_all(lib.join("Init")).unwrap();
    // Init.Prelude as slean's library build holds it: one `.slean`, no `.olean`, no `.ir`.
    let stem = stock.join("Init").join("Prelude");
    let parts: Vec<(String, Vec<u8>)> = slean_db::values::DATA_SUFFIXES
        .iter()
        .chain(slean_db::values::IR_SUFFIXES.iter())
        .filter_map(|s| {
            Some((
                s.to_string(),
                std::fs::read(format!("{}{s}", stem.display())).ok()?,
            ))
        })
        .collect();
    assert!(parts.iter().any(|(s, _)| s == ".ir"));
    let enc = slean_db::values::encode_parts(vec![slean_db::values::PartsModule {
        name: vec!["Init".into(), "Prelude".into()],
        path: lib.join("Init").join("Prelude.olean"),
        parts: parts.clone(),
    }])
    .unwrap();
    std::fs::write(
        lib.join("Init").join("Prelude.slean"),
        slean_db::values::to_file(enc).unwrap(),
    )
    .unwrap();
    let cache = tmp.join("cache");
    let modules = ["Init.Prelude".to_string()];
    let dir = shim::slean_ir_dir_with_cache(std::slice::from_ref(&lib), &modules, &cache).unwrap();
    for (s, b) in parts.iter().filter(|(s, _)| s.starts_with(".ir")) {
        let got = std::fs::read(dir.join("Init").join(format!("Prelude{s}"))).unwrap();
        assert!(got == *b, "{s} differs");
    }
    // Once: a second call finds the directory complete.
    assert_eq!(
        shim::slean_ir_dir_with_cache(std::slice::from_ref(&lib), &modules, &cache).unwrap(),
        dir
    );
    assert!(
        shim::slean_ir_dir_with_cache(
            std::slice::from_ref(&lib),
            &["Nope.Missing".to_string()],
            &cache
        )
        .is_err()
    );
    let _ = std::fs::remove_dir_all(&tmp);
}
