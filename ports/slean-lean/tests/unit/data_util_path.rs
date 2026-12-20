//! slean_lean::data::util::path: a run of lookups of modules' sources (spec 042 FR5).

use lean_obj::LString;
use lean_types::List;
use lean_types::init::prelude::{Name, NameApi as _};
use lean_types::init::system::file_path::{FilePath, FilePathApi as _};
use lean_types::prelude::*;
use slean_lean::data::util::path::{source_of, with_source_lookups};
use std::path::Path;

fn fp(p: &Path) -> FilePath {
    FilePath::mk(LString::new(&p.to_string_lossy()))
}

fn name(dotted: &str) -> Name {
    dotted
        .split('.')
        .fold(Name::anonymous(), |n, c| Name::str(n, LString::new(c)))
}

/// spec 042 FR5: inside a run, a module's source is the file `findLean` names in the source search
/// path (the first entry holding its root package), symlinks resolved as `IO.FS.realPath` resolves
/// them (a linked directory, a linked file), none for a module without a file; each found once for
/// the run (a file removed meanwhile is still the run's answer) and looked up again by the next
/// run; outside a run, nothing.
#[cfg(unix)]
#[test]
fn a_run_looks_up_each_module_s_source_once() {
    let d = std::env::temp_dir().join(format!("slean-sources-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    for dir in ["a/Foo", "b/Foo", "b/Bar", "real/Baz"] {
        std::fs::create_dir_all(d.join(dir)).unwrap();
    }
    std::fs::write(d.join("a/Foo/X.lean"), "").unwrap();
    std::fs::write(d.join("b/Foo/Y.lean"), "").unwrap();
    std::fs::write(d.join("b/Bar/Z.lean"), "").unwrap();
    std::fs::write(d.join("real/Baz/W.lean"), "").unwrap();
    std::os::unix::fs::symlink(d.join("real/Baz"), d.join("b/Baz")).unwrap();
    std::fs::write(d.join("real/T.lean"), "").unwrap();
    std::os::unix::fs::symlink(d.join("real/T.lean"), d.join("b/Bar/T.lean")).unwrap();
    let real = std::fs::canonicalize(&d).unwrap();
    let at = |p: &str| Some(real.join(p).to_string_lossy().into_owned());
    let sp = || List::from_vec(vec![fp(&d.join("a")), fp(&d.join("b"))]);
    with_source_lookups(sp(), || {
        let find = |m: &str| source_of(&name(m)).expect("in a run").expect("no error");
        assert_eq!(find("Foo.X"), at("a/Foo/X.lean"));
        // The root's first entry is `a`: `findLean` looks no further.
        assert_eq!(find("Foo.Y"), None);
        assert_eq!(find("Bar.Z"), at("b/Bar/Z.lean"));
        assert_eq!(find("Baz.W"), at("real/Baz/W.lean"), "a linked directory");
        assert_eq!(find("Bar.T"), at("real/T.lean"), "a linked file");
        assert_eq!(find("Qux.V"), None);
        std::fs::remove_file(d.join("a/Foo/X.lean")).unwrap();
        assert_eq!(find("Foo.X"), at("a/Foo/X.lean"), "found once for the run");
    });
    with_source_lookups(sp(), || {
        assert_eq!(
            source_of(&name("Foo.X")).unwrap().unwrap(),
            None,
            "the next run"
        );
    });
    assert!(source_of(&name("Bar.Z")).is_none(), "outside a run");
    let _ = std::fs::remove_dir_all(&d);
}
