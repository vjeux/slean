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
