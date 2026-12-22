//! slean_lean::env::fs_view: what an import knows of the files it reads (spec 044 FR22).

use slean_lean::env::fs_view::{
    begin_import, begin_import_in, current, current_epoch, exists, file_id, is_dir, pack_header, stamp,
};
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
        Err(lean_obj::session::Ended::Stopped(how)) => panic!("exit {}", how.code()),
        Err(lean_obj::session::Ended::Left) => unreachable!("nothing runs it elsewhere"),
    }
}

/// `bytes` written to `path` under another name, then renamed into place, as a pack is written.
fn put(path: &Path, bytes: &[u8]) {
    let tmp = path.with_extension("tmp");
    std::fs::write(&tmp, bytes).unwrap();
    std::fs::rename(&tmp, path).unwrap();
}

/// spec 044 FR22: of two imports that threads of one session begin at once, the later one's clock stays, so
/// that it is never answered by what was asked before it began.
#[test]
fn an_import_is_answered_by_nothing_before_it_began() {
    use slean_olean_abi::reader::IMPORT_CLOCK;
    in_session(|| {
        let session = lean_obj::session::current();
        std::thread::scope(|s| {
            for _ in 0..8 {
                let session = session.clone();
                s.spawn(move || {
                    let _bound = session.map(lean_obj::session::bind);
                    for _ in 0..200_000 {
                        let before = IMPORT_CLOCK.load(std::sync::atomic::Ordering::Acquire);
                        begin_import_in(Vec::new());
                        assert!(current_epoch() > Some(before));
                    }
                });
            }
        });
    });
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

/// spec 044 FR22: a program's question about the files (`current`) is answered as the running import
/// sees them, and from the file system once it is made; what the import saw stays for the parts of
/// its modules read later. (A module a file's `#eval` had built was not found, nor a removed one
/// missed.)
#[test]
fn a_question_after_the_import_is_answered_by_the_file_system() {
    in_session(|| {
        let d = scratch("after");
        let (a, b) = (d.join("a.olean"), d.join("b.olean"));
        put(&a, b"a");
        let import = begin_import();
        assert!(current(|| exists(&a)) && !current(|| exists(&b)));
        put(&b, b"b");
        assert!(!current(|| exists(&b)), "the import runs");
        drop(import);
        assert!(current(|| exists(&b)));
        assert!(!exists(&b), "a part of the import's");
        std::fs::remove_file(&a).unwrap();
        assert!(!current(|| exists(&a)) && exists(&a));
        let _ = std::fs::remove_dir_all(&d);
    });
}

/// spec 044 FR22: a directory's names answer as Lean's `pathExists` does for each file: a link to
/// nothing is no file, a link to a file or a directory is one, and the files of a directory that may
/// be entered and not listed are there.
#[cfg(unix)]
#[test]
fn a_directory_answers_as_each_of_its_files_would() {
    use std::os::unix::fs::{PermissionsExt as _, symlink};
    in_session(|| {
        let d = scratch("links");
        put(&d.join("file.olean"), b"a");
        std::fs::create_dir(d.join("Dir")).unwrap();
        symlink("nowhere", d.join("nothing.olean")).unwrap();
        symlink("nowhere", d.join("Nothing")).unwrap();
        symlink("file.olean", d.join("link.olean")).unwrap();
        symlink("Dir", d.join("Link")).unwrap();
        let hidden = d.join("Hidden");
        std::fs::create_dir(&hidden).unwrap();
        put(&hidden.join("a.olean"), b"a");
        std::fs::set_permissions(&hidden, std::fs::Permissions::from_mode(0o111)).unwrap();
        begin_import_in(vec![d.clone()]);
        for f in [
            "file.olean",
            "Dir",
            "nothing.olean",
            "Nothing",
            "link.olean",
            "Link",
        ]
        .into_iter()
        .chain(["Hidden", "Hidden/a.olean", "Hidden/b.olean", "none.olean"])
        .map(|f| d.join(f))
        {
            assert_eq!(exists(&f), f.exists(), "{}", f.display());
            assert_eq!(is_dir(&f), f.is_dir(), "{}", f.display());
            assert_eq!(stamp(&f).is_some(), f.exists(), "{}", f.display());
        }
        std::fs::set_permissions(&hidden, std::fs::Permissions::from_mode(0o755)).unwrap();
        let _ = std::fs::remove_dir_all(&d);
    });
}

/// spec 044 FR22: a file's identity as a region read records it (`file_id`, which the region
/// reader asks of each file whose shared region a read takes, and an import base of each of its
/// files) is the file system's, asked once an import while its directory is unchanged: a file
/// renamed into place after the import asked keeps the identity the import saw, and the next
/// import sees the new one.
#[test]
fn a_files_identity_is_asked_once_an_import() {
    in_session(|| {
        let d = scratch("ids");
        let f = d.join("a.olean");
        let of_path =
            |f: &Path| slean_olean::archive::FileId::of_path(f.to_str().unwrap().as_bytes());
        put(&f, b"one");
        begin_import_in(Vec::new());
        let first = file_id(&f);
        assert!(first.is_some());
        assert_eq!(first, of_path(&f), "the file system's identity");
        put(&f, b"two, longer");
        assert_eq!(file_id(&f), first, "the import keeps what it saw");
        begin_import_in(Vec::new());
        let second = file_id(&f);
        assert_ne!(second, first, "the next import sees the file replaced");
        assert_eq!(second, of_path(&f));
        assert!(file_id(&d.join("b.olean")).is_none());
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

/// spec 017 FR61, DEC-13: an in-memory compiled module pack in `slean_pack::mem_store::global()`
/// is seen by `fs_view::{exists, stamp, pack_header}`, `slean_pack::held::{find, part_hashes}`,
/// and `pack_read::PackMat::open` with zero disk files written; updating it in RAM advances its
/// identity, and flushing persists `<Pkg>.package.slean`.
#[test]
fn an_in_memory_module_pack_is_found_and_opened_without_touching_disk() {
    use slean_olean::image::{Image, Part};
    use slean_olean::writer::{Child, Compactor, Node, ObjGraph};
    use slean_pack::{adapter, held, local_pack, mem_store, records};

    struct Empty;
    impl ObjGraph for Empty {
        type Id = usize;
        fn node(&self, id: usize) -> slean_olean::Result<Node<'_, usize>> {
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

    let make = |tag: u8| -> (Vec<u8>, u64) {
        let githash = format!("{:040x}", tag as u64 + 1);
        let bytes = Compactor::new(0x1000_0000)
            .write_part(
                &Empty,
                Child::Obj(0),
                slean_base::lean_release::VERSION,
                &githash,
                slean_olean::header::FLAG_GMP,
                2,
            )
            .unwrap();
        let h = records::lake_hash(&bytes);
        let img = Image::from_parts(vec![
            Part::from_vec(PathBuf::from("RamDemo.M.olean"), bytes.clone()).unwrap(),
        ])
        .unwrap();
        let extra = vec![adapter::part_hashes_section(records::part_hashes_record(
            &[(".olean".to_string(), bytes)],
        ))];
        (
            adapter::module_pack("RamDemo.M", &img, None, extra).unwrap(),
            h,
        )
    };

    struct ResetMemMode;
    impl Drop for ResetMemMode {
        fn drop(&mut self) {
            mem_store::set_enabled(false);
        }
    }

    in_session(|| {
        let root = scratch("ram-pack");
        let lib = root.join("RamDemo/.lake/build/lib/lean");
        std::fs::create_dir_all(&lib).unwrap();
        let mod_path = lib.join("RamDemo/M.slean");

        mem_store::set_enabled(true);
        let _guard = ResetMemMode;

        let (v1_bytes, v1_hash) = make(1);
        let v1_pack = mem_store::global()
            .put_module(&lib, "RamDemo", "RamDemo.M", v1_bytes)
            .unwrap();
        assert!(!mod_path.exists(), "must not touch disk while buffered");

        begin_import_in(vec![lib.clone()]);
        assert!(exists(&mod_path));
        let st1 = stamp(&mod_path).expect("synthetic RAM stamp");
        let hdr1 = pack_header(&mod_path).expect("RAM pack header");
        assert!(!hdr1.package);
        assert_eq!(hdr1.id, Some(v1_pack.content_id));
        assert_eq!(
            held::find(&lib, "RamDemo.M"),
            Some(held::Held::Own(mod_path.clone()))
        );
        assert_eq!(
            held::part_hashes(&held::Held::Own(mod_path.clone())).unwrap(),
            vec![(".olean", v1_hash)]
        );
        // PackMat opens directly from RAM backing with zero mmap/open syscalls and materializes parts.
        let mat1 = slean_lean::env::pack_read::PackMat::open(&mod_path).unwrap();
        assert!(mat1.has_part(0, 0));
        let parts1 = slean_lean::env::pack_read::read_parts(&mod_path, false, 1).unwrap();
        assert_eq!(parts1.len(), 1);

        // Recompiling RamDemo.M in RAM advances its stamp and updates PackMat immediately.
        let (v2_bytes, v2_hash) = make(9);
        let v2_pack = mem_store::global()
            .put_module(&lib, "RamDemo", "RamDemo.M", v2_bytes)
            .unwrap();
        begin_import_in(vec![lib.clone()]);
        let st2 = stamp(&mod_path).expect("updated RAM stamp");
        assert_ne!(st1, st2);
        assert_eq!(pack_header(&mod_path).unwrap().id, Some(v2_pack.content_id));
        assert_eq!(
            held::part_hashes(&held::Held::Own(mod_path.clone())).unwrap(),
            vec![(".olean", v2_hash)]
        );
        let mat2 = slean_lean::env::pack_read::PackMat::open(&mod_path).unwrap();
        assert!(mat2.has_part(0, 0));
        assert!(!std::rc::Rc::ptr_eq(&mat1, &mat2));

        // Flush once on exit -> RamDemo.package.slean lands on disk and RAM entry clears.
        mem_store::global().flush_package(&lib).unwrap();
        assert!(!mem_store::global().contains_path(&mod_path));
        assert!(local_pack::package_pack_path(&lib, "RamDemo").is_file());
        let _ = std::fs::remove_dir_all(&root);
    });
}

/// spec 044 FR22, spec 017 DEC-10: `lake_traces::fill_pack` appends a `LakeTraces` section to a
/// module's `.slean` in place without changing its parent directory's identity. A cached mmap of
/// the pre-fill size sees the updated directory entry pointing past the old mmap; `PackMat::load`
/// must refresh `fs_view`'s stamp and re-map the grown file rather than failing with `Truncated`.
#[test]
fn a_pack_grown_in_place_by_fill_pack_is_remapped() {
    use slean_olean::image::{Image, Part};
    use slean_olean::writer::{Child, Compactor, Node, ObjGraph};
    use slean_pack::adapter;
    use slean_pack::lake_traces::{Record, Records, fill_pack, slot_section};

    struct Empty;
    impl ObjGraph for Empty {
        type Id = usize;
        fn node(&self, id: usize) -> slean_olean::Result<Node<'_, usize>> {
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

    in_session(|| {
        let root = scratch("fill_pack_remap");
        let lib = root.join("lib");
        std::fs::create_dir_all(&lib).unwrap();
        let own = lib.join("FillDemo.slean");

        let githash = format!("{:040x}", 7u64);
        let olean = Compactor::new(0x1000_0000)
            .write_part(
                &Empty,
                Child::Obj(0),
                slean_base::lean_release::VERSION,
                &githash,
                slean_olean::header::FLAG_GMP,
                2,
            )
            .unwrap();
        let img = Image::from_parts(vec![
            Part::from_vec(PathBuf::from("FillDemo.olean"), olean).unwrap(),
        ])
        .unwrap();
        let bytes = adapter::module_pack("FillDemo", &img, None, vec![slot_section()]).unwrap();
        std::fs::write(&own, &bytes).unwrap();

        // First import caches `fs_view::stamp(&own)` and `pack_read::MAPS[&own]` at the shorter size.
        begin_import_in(vec![lib.clone()]);
        let first = slean_lean::env::pack_read::PackMat::load(&own).expect("load before fill_pack");
        assert!(first.has_part(0, 0));
        drop(first);

        // Append `LakeTraces` in place (`lib`'s directory identity does NOT change).
        let mut recs = Records::default();
        recs.insert(
            "FillDemo.c.o.export.trace".to_string(),
            Record {
                data: vec![b'x'; 512],
                mtime: (1_700_000_000, 0),
            },
        );
        fill_pack(&own, &recs).expect("in-place fill_pack");

        // Next import in the same process must detect `Truncated`, refresh stamp, and re-map.
        begin_import_in(vec![lib.clone()]);
        let second =
            slean_lean::env::pack_read::PackMat::load(&own).expect("reload after fill_pack");
        assert!(second.has_part(0, 0));
        let _ = std::fs::remove_dir_all(&root);
    });
}

/// spec 044 FR22: 64 concurrent in-process sessions sharing a 61-entry search path must not
/// invalidate each other's `fs_view::dir`, `package_packs`, or `find_root` snapshots (no single
/// `Epoch { session, import }` overwrite thrashing), while a later import still observes a newly
/// added shadowing root directory.
#[test]
fn concurrent_sessions_share_dir_and_root_lookups_without_epoch_thrash() {
    use lean_obj::LString;
    use lean_types::init::prelude::{Name, NameApi as _};
    use lean_types::init::system::file_path::{FilePath, FilePathApi as _};
    use lean_types::{List, ListApi as _, OptionApi as _};
    use std::sync::{Arc, Barrier};

    let root = scratch("concurrent-64");
    let mut sp_paths = Vec::with_capacity(61);
    for i in 0..61 {
        let d = root.join(format!("pkg_{i:02}"));
        std::fs::create_dir_all(&d).unwrap();
        sp_paths.push(d);
    }
    let target_dir = sp_paths[60].join("TargetPkg");
    std::fs::create_dir_all(&target_dir).unwrap();
    put(&target_dir.join("Foo.olean"), b"olean");

    let sp_paths = Arc::new(sp_paths);
    let barrier = Arc::new(Barrier::new(64));

    // Warm once so all 64 sessions start concurrently and hit the shared clock watermark.
    let mut handles = Vec::with_capacity(64);
    let stats_before = slean_lean::env::fs_view::dir_read_count();
    for _ in 0..64 {
        let sp_paths = sp_paths.clone();
        let barrier = barrier.clone();
        handles.push(std::thread::spawn(move || {
            in_session(|| {
                begin_import_in((*sp_paths).clone());
                // All 64 sessions begin their imports before querying simultaneously so any
                // single-session `Epoch` slot would thrash 100% of calls across all 64 threads.
                barrier.wait();
                let sp = List::from_vec(
                    sp_paths
                        .iter()
                        .map(|p| FilePath::mk(LString::new(p.to_str().unwrap())))
                        .collect(),
                );
                let ext = LString::new("olean");
                let m = Name::str(
                    Name::str(Name::anonymous(), LString::new("TargetPkg")),
                    LString::new("Foo"),
                );
                let expected = sp_paths[60]
                    .join("TargetPkg/Foo.olean")
                    .to_str()
                    .unwrap()
                    .to_owned();
                let target_file = sp_paths[60].join("TargetPkg/Foo.olean");
                for _ in 0..200 {
                    assert!(exists(&target_file));
                    assert!(slean_lean::env::fs_view::is_dir(
                        &sp_paths[60].join("TargetPkg")
                    ));
                    assert!(slean_lean::env::pack_read::package_packs(&sp_paths[0]).is_empty());
                    let found =
                        slean_lean::data::util::path::find_with_ext(sp.clone(), &ext, m.clone())
                            .unwrap();
                    let got = found.get().expect("found TargetPkg").to_string();
                    assert_eq!(got.as_str(), expected);
                }
            });
        }));
    }
    for h in handles {
        h.join().unwrap();
    }
    let stats_after = slean_lean::env::fs_view::dir_read_count();
    let delta = stats_after.saturating_sub(stats_before);
    // 64 sessions * 200 iterations * 61 directories would list 780,000 and more if each import undid the others;
    // with `IMPORT_CLOCK` and `ROOT_CACHE`, every directory is listed once or twice a burst.
    assert!(
        delta < 2_500,
        "the 64 concurrent sessions listed {delta} directories"
    );

    // Verify invalidation: adding a shadowing `TargetPkg` in entry 0 is seen by the next import.
    let shadow_dir = sp_paths[0].join("TargetPkg");
    std::fs::create_dir_all(&shadow_dir).unwrap();
    put(&shadow_dir.join("Foo.olean"), b"shadow");
    in_session(|| {
        begin_import_in((*sp_paths).clone());
        let sp = List::from_vec(
            sp_paths
                .iter()
                .map(|p| FilePath::mk(LString::new(p.to_str().unwrap())))
                .collect(),
        );
        let ext = LString::new("olean");
        let m = Name::str(
            Name::str(Name::anonymous(), LString::new("TargetPkg")),
            LString::new("Foo"),
        );
        let found = slean_lean::data::util::path::find_with_ext(sp, &ext, m).unwrap();
        let got = found.get().expect("found shadowed TargetPkg").to_string();
        assert_eq!(
            got.as_str(),
            sp_paths[0].join("TargetPkg/Foo.olean").to_str().unwrap(),
            "next import must observe newly created shadowing root in entry 0"
        );
    });

    let _ = std::fs::remove_dir_all(&root);
}

/// spec 044 FR22, FR8: a relative search-path entry alongside an empty entry (e.g.
/// `LEAN_PATH="exact_slices_dir:"` when `LEAN_PATH` was unset) must still find its modules and
/// resolve against the bound session's own working directory without recursing `fs_view::dir` into
/// `parent == ""` (`ENOENT`) or aliasing sessions in different working directories.
#[test]
fn relative_search_path_with_empty_entry_and_session_cwd_finds_root() {
    use lean_obj::LString;
    use lean_types::init::prelude::{Name, NameApi as _};
    use lean_types::init::system::file_path::{FilePath, FilePathApi as _};
    use lean_types::{List, ListApi as _, OptionApi as _};

    let root = scratch("rel-sp-empty");
    let cwd_a = root.join("sess_a");
    let cwd_b = root.join("sess_b");
    let rel_a = cwd_a.join("exact_slices_dir");
    let rel_b = cwd_b.join("exact_slices_dir");
    std::fs::create_dir_all(&rel_a).unwrap();
    std::fs::create_dir_all(&rel_b).unwrap();
    put(&rel_a.join("Base.olean"), b"olean-a");
    put(&rel_b.join("Other.slean"), b"slean-b");

    // Session A: `LEAN_PATH="exact_slices_dir:"` finds `Base.olean`, not `Other.slean`.
    in_session(|| {
        slean_rt::session::change_dir(cwd_a.as_os_str().as_encoded_bytes())
            .expect("session bound")
            .expect("chdir sess_a");
        begin_import_in(vec![PathBuf::from("exact_slices_dir"), PathBuf::from("")]);
        let sp = List::from_vec(vec![
            FilePath::mk(LString::new("exact_slices_dir")),
            FilePath::mk(LString::new("")),
        ]);
        let base = Name::str(Name::anonymous(), LString::new("Base"));
        let other = Name::str(Name::anonymous(), LString::new("Other"));
        let found =
            slean_lean::data::util::path::find_with_ext(sp.clone(), &LString::new("olean"), base)
                .unwrap();
        assert_eq!(
            found
                .get()
                .expect("found Base in sess_a")
                .to_string()
                .as_str(),
            "exact_slices_dir/Base.olean"
        );
        let miss =
            slean_lean::data::util::path::find_with_ext(sp, &LString::new("slean"), other).unwrap();
        assert!(miss.get().is_none(), "sess_a must not see sess_b's Other");
    });

    // Session B: same relative `LEAN_PATH="exact_slices_dir:"` in `cwd_b` finds `Other.slean`, not `Base.olean`.
    in_session(|| {
        slean_rt::session::change_dir(cwd_b.as_os_str().as_encoded_bytes())
            .expect("session bound")
            .expect("chdir sess_b");
        begin_import_in(vec![PathBuf::from("exact_slices_dir"), PathBuf::from("")]);
        let sp = List::from_vec(vec![
            FilePath::mk(LString::new("exact_slices_dir")),
            FilePath::mk(LString::new("")),
        ]);
        let base = Name::str(Name::anonymous(), LString::new("Base"));
        let other = Name::str(Name::anonymous(), LString::new("Other"));
        let found =
            slean_lean::data::util::path::find_with_ext(sp.clone(), &LString::new("slean"), other)
                .unwrap();
        assert_eq!(
            found
                .get()
                .expect("found Other in sess_b")
                .to_string()
                .as_str(),
            "exact_slices_dir/Other.slean"
        );
        let miss =
            slean_lean::data::util::path::find_with_ext(sp, &LString::new("olean"), base).unwrap();
        assert!(miss.get().is_none(), "sess_b must not see sess_a's Base");
    });

    // Also test process-cwd relative single-component path (no session `change_dir`, matching
    // `exact_slices.lean`'s child process with `LEAN_PATH="dir:"` where `dir.parent() == Some("")`
    // and `""` is in roots). `cargo test -p slean-lean` runs with cwd `ports/slean-lean`.
    in_session(|| {
        begin_import_in(vec![PathBuf::from("src"), PathBuf::from("")]);
        assert!(
            slean_lean::env::fs_view::is_dir(Path::new("src/env")),
            "relative dir must not be hidden by an empty root in LEAN_PATH"
        );
        assert!(
            exists(Path::new("src/lib.rs")),
            "file under relative dir must not be hidden by an empty root in LEAN_PATH"
        );
    });

    let _ = std::fs::remove_dir_all(&root);
}

/// spec 044 FR22: the next import sees what changed no directory's time: a file rewritten in place (a
/// copy of another build over this one), and a file renamed in the tick of the clock its directory
/// was listed in.
#[test]
fn what_changes_no_directory_s_time_is_seen_by_the_next_import() {
    in_session(|| {
        let d = scratch("ticks");
        let (a, b) = (d.join("a.olean"), d.join("b.olean"));
        put(&a, b"one");
        begin_import_in(Vec::new());
        let first = file_id(&a);
        assert!(first.is_some());
        std::fs::write(&a, b"another").unwrap();
        begin_import_in(Vec::new());
        assert_ne!(file_id(&a), first, "rewritten in place");
        let listed = std::fs::metadata(&d).unwrap().modified().unwrap();
        std::fs::rename(&a, &b).unwrap();
        let dir = std::fs::File::open(&d).unwrap();
        // (Windows sets no directory's time so)
        let _ = dir.set_modified(listed);
        begin_import_in(Vec::new());
        assert!(exists(&b) && !exists(&a), "renamed");
        let _ = std::fs::remove_dir_all(&d);
    });
}
