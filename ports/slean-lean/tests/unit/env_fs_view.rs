//! slean_lean::env::fs_view: what an import knows of the files it reads (spec 044 FR22).

use slean_lean::env::fs_view::{begin_import_in, exists, pack_header, stamp};
use std::path::{Path, PathBuf};

/// A fresh directory of this test's own.
fn scratch(name: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("slean-fs-view-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).unwrap();
    d
}

/// `f` in a session of its own, so that its imports are its own (the tests' threads share no
/// import).
pub fn in_session(f: impl FnOnce()) {
    let s = lean_obj::session::Session::new();
    match s.run(f) {
        Ok(()) => {}
        Err(lean_obj::session::Ended::Panic(m)) => panic!("{m}"),
        Err(lean_obj::session::Ended::Exit(c)) => panic!("exit {c}"),
    }
}

/// `bytes` written to `path` under another name, then renamed into place, as a pack is written.
fn put(path: &Path, bytes: &[u8]) {
    let tmp = path.with_extension("tmp");
    std::fs::write(&tmp, bytes).unwrap();
    std::fs::rename(&tmp, path).unwrap();
}

/// spec 044 FR22: an import reads a directory once: a file made in it after the import first asked
/// is not seen until the next import, which sees it, as it sees a file removed; a thread outside
/// any import is answered by the file system every time.
#[test]
fn an_import_reads_a_directory_once() {
    in_session(|| {
        let d = scratch("once");
        put(&d.join("a.olean"), b"a");
        assert!(
            exists(&d.join("a.olean")),
            "outside any import: the file system's answer"
        );
        std::fs::remove_file(d.join("a.olean")).unwrap();
        assert!(!exists(&d.join("a.olean")));
        put(&d.join("a.olean"), b"a");
        begin_import_in(Vec::new());
        assert!(exists(&d.join("a.olean")));
        assert!(!exists(&d.join("b.olean")));
        put(&d.join("b.olean"), b"b");
        assert!(!exists(&d.join("b.olean")), "the import keeps what it saw");
        assert!(stamp(&d.join("b.olean")).is_none());
        begin_import_in(Vec::new());
        assert!(
            exists(&d.join("b.olean")),
            "the next import sees the new file"
        );
        assert!(stamp(&d.join("b.olean")).is_some());
        std::fs::remove_file(d.join("a.olean")).unwrap();
        assert!(exists(&d.join("a.olean")));
        begin_import_in(Vec::new());
        assert!(!exists(&d.join("a.olean")), "and the file removed");
        let _ = std::fs::remove_dir_all(&d);
    });
}

/// spec 044 FR22: under a search-path directory, a directory its parent lacks is answered from the
/// parent's names (an installed package's `lib/lean` holding only its package pack answers for
/// every module): made later, it is seen by the next import.
#[test]
fn a_directory_a_root_lacks_is_not_there() {
    in_session(|| {
        let root = scratch("root");
        put(&root.join("cdn.package.slean"), b"not a pack");
        let module = root.join("Mathlib/Order/Basic.olean");
        begin_import_in(vec![root.clone()]);
        assert!(!exists(&module));
        assert!(!exists(&module.with_extension("slean")));
        std::fs::create_dir_all(module.parent().unwrap()).unwrap();
        put(&module.with_extension("slean"), b"x");
        assert!(
            !exists(&module.with_extension("slean")),
            "the import keeps what it saw"
        );
        begin_import_in(vec![root.clone()]);
        assert!(
            exists(&module.with_extension("slean")),
            "an overlay made since is seen"
        );
        let _ = std::fs::remove_dir_all(&root);
    });
}

/// spec 044 FR22: a pack's header is read again when the file is replaced (renamed into place), and
/// a file that is no pack has none.
#[test]
fn a_replaced_pack_is_read_again() {
    in_session(|| {
        let d = scratch("header");
        let p = d.join("M.slean");
        let header = |profile: u8, id: u8| {
            let mut h = vec![0u8; 80];
            h[..8].copy_from_slice(&slean_pack::format::MAGIC);
            h[12] = profile;
            h[48..80].fill(id);
            h
        };
        let module = slean_pack::format::Profile::Module as u8;
        let package = slean_pack::format::Profile::Package as u8;
        put(&p, &header(module, 1));
        begin_import_in(Vec::new());
        let h = pack_header(&p).expect("a pack");
        assert!(!h.package);
        assert_eq!(h.id, Some([1; 32]));
        begin_import_in(Vec::new());
        put(&p, &header(package, 2));
        begin_import_in(Vec::new());
        let h = pack_header(&p).expect("a pack");
        assert!(h.package);
        assert_eq!(h.id, Some([2; 32]));
        put(&d.join("N.slean"), b"SLEANDB1 not a pack");
        begin_import_in(Vec::new());
        assert_eq!(pack_header(&d.join("N.slean")), None);
        let _ = std::fs::remove_dir_all(&d);
    });
}
