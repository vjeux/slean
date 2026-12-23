//! Unit tests of `slean_lean::server::server::utils`: a run of lookups of modules' sources (spec 042 FR5).

use lean_obj::LString;
use lean_types::List;
use lean_types::init::system::file_path::FilePath;
use lean_types::names::printed as name;
use lean_types::prelude::*;
use slean_lean::server::server::utils::{document_uri_from_module_q, with_source_lookups};
use std::path::Path;

fn fp(p: &Path) -> FilePath {
    FilePath::mk(LString::new(&p.to_string_lossy()))
}

/// spec 042 FR5: inside a run, a module's URI is that of the file `findModuleWithExt` names in the source search
/// path (the first entry holding its root package), symlinks resolved as `IO.FS.realPath` resolves
/// them (a linked directory, a linked file), none for a module without a file, a link that leads
/// nowhere among these; each found once for the run (a file removed meanwhile is still the run's
/// answer), a name's text no other name's (`A.1`, `A.«1»`), and looked up again by the next run;
/// outside a run, nothing.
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
    std::os::unix::fs::symlink("gone.lean", d.join("b/Bar/Dead.lean")).unwrap();
    std::os::unix::fs::symlink("Loop.lean", d.join("b/Bar/Loop.lean")).unwrap();
    std::fs::write(d.join("b/Bar/1.lean"), "").unwrap();
    let real = std::fs::canonicalize(&d).unwrap();
    let at = |p: &str| Some(format!("file://{}", real.join(p).display()));
    let sp = || List::from_vec(vec![fp(&d.join("a")), fp(&d.join("b"))]);
    with_source_lookups(sp(), || {
        let find = |m: &str| {
            let uri = document_uri_from_module_q(name(m)).expect("no error");
            uri.get().map(|uri| uri.as_str().to_owned())
        };
        assert_eq!(find("Foo.X"), at("a/Foo/X.lean"));
        // The root's first entry is `a`: `findLean` looks no further.
        assert_eq!(find("Foo.Y"), None);
        assert_eq!(find("Bar.Z"), at("b/Bar/Z.lean"));
        assert_eq!(find("Baz.W"), at("real/Baz/W.lean"), "a linked directory");
        assert_eq!(find("Bar.T"), at("real/T.lean"), "a linked file");
        assert_eq!(find("Bar.Dead"), None, "a link to a file that's gone");
        assert_eq!(find("Bar.Loop"), None, "a link to itself");
        // (a number is no part of a module's path)
        assert_eq!(find("Bar.1"), None);
        assert_eq!(find("Bar.«1»"), at("b/Bar/1.lean"), "after the number");
        assert_eq!(find("Qux.V"), None);
        std::fs::remove_file(d.join("a/Foo/X.lean")).unwrap();
        assert_eq!(find("Foo.X"), at("a/Foo/X.lean"), "found once for the run");
    });
    with_source_lookups(sp(), || {
        let again = document_uri_from_module_q(name("Foo.X")).expect("no error");
        assert!(again.get().is_none(), "the next run");
    });
    // (the source search path of this process)
    let outside = document_uri_from_module_q(name("Bar.Z")).expect("no error");
    assert!(outside.get().is_none(), "outside a run");
    let _ = std::fs::remove_dir_all(&d);
}
