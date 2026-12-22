//! slean_lean::env::native_slean: what `lean --deps` names for an import (spec 017 FR44).

use lean_obj::LString;
use lean_types::init::prelude::{Name, NameApi as _};
use lean_types::init::system::file_path::{FilePath, FilePathApi as _};
use slean_lean::env::native_slean::deps_file;
use std::path::Path;

fn fp(p: &Path) -> FilePath {
    FilePath::mk(LString::new(&p.to_string_lossy()))
}

fn named(f: &FilePath) -> String {
    f.to_string().as_str().to_owned()
}

/// spec 017 FR44: `lean --deps` names an import's `.olean` when it is on disk, as stock prints it,
/// and otherwise the file that holds the module natively (here its own `.slean`, a module pack),
/// which a `make` rule built from the list (`leanmake`) can see; a `.slean` that is no pack (an
/// earlier slean's value store, which no reader reads) holds nothing. (A package pack of the
/// directory is asked first, `pack_read::holder_of`: env_pack_read's tests.)
#[test]
fn deps_name_the_file_that_holds_a_module() {
    let dir = std::env::temp_dir().join(format!("slean-deps-file-{}", std::process::id()));
    std::fs::create_dir_all(dir.join("A")).unwrap();
    let m = Name::str(
        Name::str(Name::anonymous(), LString::new("A")),
        LString::new("B"),
    );
    let olean = dir.join("A").join("B.olean");
    let own = dir.join("A").join("B.slean");
    std::fs::write(&own, b"SLEANDB1 an earlier slean's value store").unwrap();
    assert_eq!(named(&deps_file(&m, &fp(&olean))), olean.to_string_lossy());
    // A module pack's header (what `is_pack_file` reads of it).
    let mut pack = slean_pack::format::MAGIC.to_vec();
    pack.extend_from_slice(&[0u8; 24]);
    std::fs::write(&own, pack).unwrap();
    assert_eq!(named(&deps_file(&m, &fp(&olean))), own.to_string_lossy());
    std::fs::write(&olean, b"its .olean").unwrap();
    assert_eq!(named(&deps_file(&m, &fp(&olean))), olean.to_string_lossy());
    std::fs::remove_dir_all(&dir).unwrap();
}

/// spec 044 FR3, spec 017 FR48: a run's module stores the proofs its own elaboration added, and none of
/// another run's in the process, whose module may have the same name (two packages' `Main`, built at once).
#[test]
fn a_run_stores_its_own_proofs() {
    use lean_obj::session::Session;
    use slean_lean::env::native_slean::{add_proof_entries, take_proof_entries};
    let (a, b) = (Session::new(), Session::new());
    let (of_a, of_b) = (([1; 32], b"a".to_vec()), ([2; 32], b"b".to_vec()));
    a.run(|| add_proof_entries(vec![of_a.clone()])).unwrap();
    b.run(|| add_proof_entries(vec![of_b.clone()])).unwrap();
    assert_eq!(a.run(take_proof_entries).unwrap(), [of_a]);
    assert_eq!(b.run(take_proof_entries).unwrap(), [of_b]);
    assert!(a.run(take_proof_entries).unwrap().is_empty(), "taken once");
}
