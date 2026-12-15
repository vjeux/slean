//! Lean 4.38's inductive flags (spec 014 FR27): `isImpredicative`, `isK`, `hasProjections`,
//! `hasEta` and `hasLargeElim`, declared on every inductive type of a Lean 4.38 export, which its
//! kernel checks and obeys.
//!
//! `data/renovation` holds gruszka's tests of them (github.com/... tests/adv, lean4export 3.1
//! and 3.2 of Lean 4.38 files, Apache-2.0 / MIT): every `good_*` declares only what Lean 4.38's
//! kernel accepts, every `bad_*` something it rejects (a flag its declaration does not allow, a
//! projection, eta or large elimination the flags forbid).

use slean_kernel::nbe::check_export_nbe;
use slean_kernel::{CheckOptions, Failure, check_export_with};

/// spec 014 FR27: both kernels accept every `good_*` and reject every `bad_*` of gruszka's
/// tests of Lean 4.38's inductive flags.
#[test]
fn lean_4_38s_inductive_flags_are_checked_and_obeyed() {
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/data/renovation");
    let mut files: Vec<_> = std::fs::read_dir(&dir)
        .expect("the data directory")
        .map(|e| e.expect("an entry").path())
        .collect();
    files.sort();
    let mut wrong = Vec::new();
    let mut n = 0;
    for path in files {
        let name = path.file_name().unwrap().to_string_lossy().to_string();
        let good = name.starts_with("good_");
        let bytes = std::fs::read(&path).expect("read");
        let ex = match slean_ndjson::read_bytes(&bytes, 1) {
            Ok(ex) => ex,
            Err(e) => {
                if good {
                    wrong.push(format!("{name}: unreadable: {e}"));
                }
                n += 1;
                continue;
            }
        };
        assert!(!ex.renovation.is_empty(), "{name} has Lean 4.38's flags");
        let opts = CheckOptions {
            threads: 1,
            renovation: slean_kcheck::renovation_of(&ex),
            ..CheckOptions::default()
        };
        let (store, decls) = (&ex.store, &ex.decls);
        let (nbe, reference) = std::thread::scope(|s| {
            let nbe = std::thread::Builder::new()
                .stack_size(256 << 20)
                .spawn_scoped(s, || check_export_nbe(store, decls, &opts).result)
                .expect("spawn");
            let reference = std::thread::Builder::new()
                .stack_size(256 << 20)
                .spawn_scoped(s, || check_export_with(store, decls, &opts).result)
                .expect("spawn");
            (
                nbe.join().expect("nbe"),
                reference.join().expect("reference"),
            )
        });
        for (kernel, r) in [("nbe", &nbe), ("reference", &reference)] {
            match (good, r) {
                (true, Ok(())) => {}
                (false, Err(e)) if e.error.failure == Failure::Reject => {}
                (true, Err(e)) => wrong.push(format!("{name}: {kernel} refuses: {e}")),
                (false, Ok(())) => wrong.push(format!("{name}: {kernel} accepts")),
                (false, Err(e)) => wrong.push(format!("{name}: {kernel} declines: {e}")),
            }
        }
        n += 1;
    }
    assert!(n >= 100, "{n} files");
    assert!(
        wrong.is_empty(),
        "{} wrong:\n{}",
        wrong.len(),
        wrong.join("\n")
    );
}
