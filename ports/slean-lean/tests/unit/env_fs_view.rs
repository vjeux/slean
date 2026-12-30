//! slean_lean::env::fs_view: what an import knows of the files it reads (spec 044 FR22).

use slean_lean::env::fs_view::{
    Import, begin_import_in, epoch, exists, file_id, is, is_dir, now, pack, real,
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
                        assert!(epoch() > Some(before));
                    }
                });
            }
        });
    });
}

/// Waits until the last change of a directory is long enough ago for a listing to be believed.
fn let_it_settle() {
    std::thread::sleep(slean_base::file::SETTLED + std::time::Duration::from_millis(50));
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
        let_it_settle();
        begin_import_in(Vec::new());
        assert!(exists(&d.join("a.olean")));
        assert!(!exists(&d.join("b.olean")));
        put(&d.join("b.olean"), b"b");
        assert!(!exists(&d.join("b.olean")), "the import keeps what it saw");
        assert!(file_id(&d.join("b.olean")).is_none());
        begin_import_in(Vec::new());
        assert!(
            exists(&d.join("b.olean")),
            "the next import sees the new file"
        );
        assert!(file_id(&d.join("b.olean")).is_some());
        std::fs::remove_file(d.join("a.olean")).unwrap();
        assert!(exists(&d.join("a.olean")));
        begin_import_in(Vec::new());
        assert!(!exists(&d.join("a.olean")), "and the file removed");
        let _ = std::fs::remove_dir_all(&d);
    });
}

/// spec 044 FR22: what isn't in the listing of a directory that was written to a moment ago is asked for by itself. On btrfs
/// a file that is always there, renamed over the one before while the directory is listed, is missing from the listing (1 of
/// 100 while a module was built again and again): an import found no such module, or took an older one for it.
#[test]
fn a_listing_is_believed_once_its_directory_is_left_alone() {
    in_session(|| {
        let d = scratch("written-to");
        let (a, b) = (d.join("a.olean"), d.join("b.olean"));
        put(&a, b"a");
        begin_import_in(Vec::new());
        assert!(exists(&a) && !exists(&b));
        // (as if it had been there)
        put(&b, b"b");
        assert!(exists(&b));
        assert!(file_id(&b).is_some());
        let _ = std::fs::remove_dir_all(&d);
    });
}

/// spec 044 FR22: a program's question about the files (`now`) is answered by the file system,
/// while an import of its session runs too (an initializer asks in it, another thread beside it);
/// what the import saw answers for its modules' parts alone.
#[test]
fn a_programs_question_is_answered_by_the_file_system() {
    in_session(|| {
        let d = scratch("after");
        let (a, b) = (d.join("a.olean"), d.join("b.olean"));
        put(&a, b"a");
        begin_import_in(Vec::new());
        assert!(exists(&a) && !exists(&b) && now(|| exists(&a)) && !now(|| exists(&b)));
        put(&b, b"b");
        std::fs::remove_file(&a).unwrap();
        assert!(now(|| exists(&b)) && !now(|| exists(&a)));
        assert!(exists(&a), "a part of the import's");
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
            assert_eq!(file_id(&f).is_some(), f.exists(), "{}", f.display());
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
        let of_path = |f: &Path| slean_base::file::FileId::at(f, true);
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
        slean_test_env::store_over(&f, b"two, LONGER");
        begin_import_in(Vec::new());
        assert_ne!(file_id(&f), second, "and stored over, its time put back");
        assert!(file_id(&d.join("b.olean")).is_none());
        let _ = std::fs::remove_dir_all(&d);
    });
}

/// spec 044 FR22, spec 017 FR80: a directory's real path, which says whose modules an installed pack stands for there, is
/// asked once an import: a link that leads elsewhere since is seen by the next one.
#[test]
#[cfg(unix)]
fn a_directory_s_real_path_is_asked_once_an_import() {
    use std::os::unix::fs::symlink;
    in_session(|| {
        let d = scratch("real").canonicalize().unwrap();
        let [one, two, link] = ["one", "two", "link"].map(|name| d.join(name));
        for dir in [&one, &two] {
            std::fs::create_dir(dir).unwrap();
        }
        symlink(&one, &link).unwrap();
        begin_import_in(Vec::new());
        assert_eq!(real(&link).as_ref(), Some(&one));
        std::fs::remove_file(&link).unwrap();
        symlink(&two, &link).unwrap();
        assert_eq!(
            real(&link).as_ref(),
            Some(&one),
            "the import keeps what it saw"
        );
        assert_eq!(
            now(|| real(&link)).as_ref(),
            Some(&two),
            "a program's question"
        );
        begin_import_in(Vec::new());
        assert_eq!(real(&link).as_ref(), Some(&two));
        assert_eq!(real(&d.join("none")), None);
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

/// The pack of a module `name` with nothing in it, Lean's version said to be `4.0.<n>`, and a slot for Lake's records.
pub(crate) fn a_module(name: &str, n: u8) -> Vec<u8> {
    use slean_olean::image::{Image, Part};
    use slean_olean::writer::{Child, Compactor, Node, ObjGraph};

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

    let olean = Compactor::new(0x1000_0000)
        .write_part(
            &Empty,
            Child::Obj(0),
            &format!("4.0.{n}"),
            slean_base::lean_release::GITHASH,
            slean_olean::header::FLAG_GMP,
            2,
        )
        .unwrap();
    let part = Part::from_vec(PathBuf::from(format!("{name}.olean")), olean).unwrap();
    let img = Image::from_parts(vec![part]).unwrap();
    let slot = slean_pack::lake_traces::slot_section();
    let module = slean_base::names::printed(name).collect();
    slean_pack::adapter::module_pack(&module, &img, None, vec![slot]).unwrap()
}

/// spec 044 FR22: an import opens a pack once, whoever asks, and the next one gets the same while the file is what it
/// was; a file put in its place is another pack, and what it is, a module's, a package's or no pack at all, is asked
/// again.
#[test]
fn a_replaced_pack_is_read_again() {
    use slean_pack::held::Is;
    use slean_pack::raw::Pack;
    use std::sync::Arc;
    in_session(|| {
        let d = scratch("header");
        let p = d.join("M.slean");
        let read = || pack(&p).ok().expect("a pack");
        put(&p, &a_module("M", 1));
        begin_import_in(Vec::new());
        let (one, again) = (read(), read());
        assert!(Arc::ptr_eq(&one, &again), "opened once an import");
        assert_eq!(is(&p), Is::Pack);
        let module = Pack::of_bytes(a_module("M", 2)).unwrap();
        put(&p, &slean_pack::merge::package(&[&module]).unwrap());
        assert!(Arc::ptr_eq(&one, &read()), "the import keeps what it saw");
        begin_import_in(Vec::new());
        let two = read();
        assert_ne!((one.key(), one.content_id), (two.key(), two.content_id));
        assert_eq!(is(&p), Is::Package);
        put(&p, b"SLEANDB1 not a pack");
        begin_import_in(Vec::new());
        assert!(pack(&p).is_err());
        assert_eq!(is(&p), Is::None);
        let _ = std::fs::remove_dir_all(&d);
    });
}

/// spec 044 FR22: the next import has the pack that this one had while its file is the same version, written in place it hasn't: of the
/// same length and with its old time, as a build's copy over it can leave it.
#[test]
fn a_pack_written_in_place_is_read_again() {
    use std::sync::Arc;
    in_session(|| {
        let d = scratch("in-place");
        let p = d.join("M.slean");
        let read = || pack(&p).ok().expect("a pack");
        let (one, two) = (a_module("M", 1), a_module("M", 2));
        assert_eq!(one.len(), two.len());
        put(&p, &one);
        let_it_settle();
        begin_import_in(Vec::new());
        let first = read();
        begin_import_in(Vec::new());
        assert!(Arc::ptr_eq(&first, &read()), "it's the same file");
        let written = slean_base::file::written(&std::fs::metadata(&p).unwrap()).unwrap();
        let f = std::fs::File::options().write(true).open(&p).unwrap();
        std::io::Write::write_all(&mut &f, &two).unwrap();
        f.set_modified(written).unwrap();
        drop(f);
        begin_import_in(Vec::new());
        let second = read();
        assert_ne!(first.content_id, second.content_id);
        assert_eq!(
            second.content_id,
            slean_pack::raw::Pack::of_bytes(two).unwrap().content_id
        );
        let _ = std::fs::remove_dir_all(&d);
    });
}

/// spec 044 FR22: an import is under way, and it has asked for the pack of `Y`, or another session's import has. Then a build puts a new one there, and a new one of `X`, which imports it. The import takes
/// that `X`, and then the new `Y`: from modules' own packs, and from packages'. But where it takes nothing that's new, it stays with the version that it has of a package.
#[test]
fn an_import_has_no_older_version_of_what_a_new_module_imports() {
    use slean_olean_abi::reader::reading_for;
    use slean_pack::raw::Pack;
    let own = a_module;
    let package = |name: &str, n| {
        let module = Pack::of_bytes(a_module(name, n)).unwrap();
        slean_pack::merge::package(&[&module]).unwrap()
    };
    type Of<'a> = &'a dyn Fn(&str, u8) -> Vec<u8>;
    let kinds: [(&str, Of<'_>); 2] = [("own", &own), ("package", &package)];
    let cases = kinds.iter().flat_map(|k| [(k, true), (k, false)]);
    let cases: Vec<_> = cases
        .map(|((kind, of), by_another)| {
            let what = format!("{kind}, by another: {by_another}");
            let d = scratch(&format!("several-{kind}-{by_another}"));
            for m in ["Y", "X", "Z"] {
                put(&d.join(m), &of(m, 1));
            }
            (what, d, of, by_another)
        })
        .collect();
    let_it_settle();
    for (what, d, of, by_another) in cases {
        let id = |m, n| Pack::of_bytes(of(m, n)).unwrap().content_id;
        in_session(|| {
            let read = |m: &str| pack(&d.join(m)).ok().expect("a pack");
            begin_import_in(Vec::new());
            let z = reading_for(epoch().unwrap(), || read("Z"));
            // (whoever has asked for it keeps it)
            let had = std::sync::Mutex::new(None);
            let asks = || {
                begin_import_in(Vec::new());
                let y = reading_for(epoch().unwrap(), || read("Y"));
                *had.lock().unwrap() = Some(y);
            };
            let another = || in_session(asks);
            begin_import_in(Vec::new());
            let ids = reading_for(epoch().unwrap(), || {
                match by_another {
                    true => std::thread::scope(|s| s.spawn(another).join()).unwrap(),
                    false => *had.lock().unwrap() = Some(read("Y")),
                }
                // (this one was there before both)
                assert_eq!(read("Z").content_id, z.content_id);
                put(&d.join("Y"), &of("Y", 2));
                let still = read("Y").content_id;
                put(&d.join("X"), &of("X", 2));
                [still, read("X").content_id, read("Y").content_id]
            });
            let first = had.lock().unwrap().take().unwrap().content_id;
            assert_eq!(first, id("Y", 1), "{what}");
            assert_eq!(ids, [id("Y", 1), id("X", 2), id("Y", 2)], "{what}");
        });
        let _ = std::fs::remove_dir_all(&d);
    }
}

/// spec 044 FR22: the same where `Y` is written in place moments after it was made, of the same length and with its old time: in the same step of the clock its identity can be what it was.
#[test]
fn an_import_reads_a_pack_again_that_was_just_written() {
    use slean_olean_abi::reader::reading_for;
    let d = scratch("just-written");
    let id = |m, n| {
        let pack = slean_pack::raw::Pack::of_bytes(a_module(m, n)).unwrap();
        pack.content_id
    };
    for round in 0..200 {
        put(&d.join("Y"), &a_module("Y", 1));
        in_session(|| {
            let read = |m: &str| pack(&d.join(m)).ok().expect("a pack").content_id;
            begin_import_in(Vec::new());
            let ids = reading_for(epoch().unwrap(), || {
                let y = read("Y");
                std::fs::write(d.join("Y"), a_module("Y", 2)).unwrap();
                put(&d.join("X"), &a_module("X", 2));
                [y, read("X"), read("Y")]
            });
            assert_eq!(ids, [id("Y", 1), id("X", 2), id("Y", 2)], "round {round}");
        });
    }
    let _ = std::fs::remove_dir_all(&d);
}

/// spec 044 FR22: that a file isn't there is an answer as its version is one. An import has found no `Y`; then a build puts one there, or its directory, and a new `X`. Once the import has taken that `X`
/// it finds `Y`, and not before.
#[test]
fn an_import_finds_what_was_there_before_a_module_that_it_has() {
    use slean_olean_abi::reader::reading_for;
    let d = scratch("not-there");
    put(&d.join("X"), &a_module("X", 1));
    let_it_settle();
    in_session(|| {
        begin_import_in(vec![d.clone()]);
        reading_for(epoch().unwrap(), || {
            let (y, below) = (d.join("Y"), d.join("P/Z"));
            let there = || [exists(&y), exists(&below), is_dir(&d.join("P"))];
            assert_eq!(there(), [false; 3]);
            put(&y, &a_module("Y", 1));
            std::fs::create_dir(d.join("P")).unwrap();
            put(&below, &a_module("Z", 1));
            assert_eq!(there(), [false; 3], "the import keeps what it saw");
            put(&d.join("X"), &a_module("X", 2));
            assert!(pack(&d.join("X")).is_ok());
            assert_eq!(there(), [true; 3]);
            // (and what was there is asked where it's read: here nobody has said since that it's gone)
            assert!(file_id(&y).is_some());
        });
    });
    let _ = std::fs::remove_dir_all(&d);
}

/// spec 044 FR22: that a module has no pack of its own is its directory's to say, once an import, and nothing is opened
/// for it.
#[test]
fn a_module_without_a_pack_of_its_own_is_known_by_its_directory() {
    use slean_pack::held::Is;
    in_session(|| {
        let d = scratch("no-pack");
        let p = d.join("M.slean");
        let_it_settle();
        begin_import_in(Vec::new());
        assert_eq!(is(&p), Is::None);
        put(&p, &a_module("M", 1));
        assert_eq!(is(&p), Is::None, "the import keeps what it saw");
        begin_import_in(Vec::new());
        assert_eq!(is(&p), Is::Pack);
        let _ = std::fs::remove_dir_all(&d);
    });
}

/// spec 044 FR22, spec 017 DEC-10: `lake_traces::fill_pack` writes Lake's records into a module's `.slean` in place,
/// without changing its directory's identity. A mapping made before is too short for what the header says then: the
/// next import opens the file again rather than failing with `Truncated`.
#[test]
fn a_pack_grown_in_place_by_fill_pack_is_remapped() {
    use slean_lean::env::pack_read::PackMat;
    use slean_pack::lake_traces::{Record, Records, fill_pack};

    in_session(|| {
        let root = scratch("fill_pack_remap");
        let lib = root.join("lib");
        std::fs::create_dir_all(&lib).unwrap();
        let own = lib.join("FillDemo.slean");

        std::fs::write(&own, a_module("FillDemo", 7)).unwrap();

        begin_import_in(vec![lib.clone()]);
        let first = PackMat::open(&own).expect("opened before fill_pack");
        assert!(first.has_part(0, 0));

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

        begin_import_in(vec![lib.clone()]);
        let second = PackMat::open(&own).expect("opened after fill_pack");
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
                    let packs = slean_pack::held::packages(&Import, &sp_paths[0]);
                    assert_eq!(packs.count(), 0);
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
    // with `IMPORT_CLOCK`, every directory is listed once or twice a burst.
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

/// spec 044 FR22: an import asks once in which directory of the search path a package lies, whichever of its threads asks. One that's
/// put into an earlier directory while it runs is the next import's, and a program's at once. (These directories were written to a moment
/// ago, so that a file missing in their listing is asked for by itself: asked again, the import would find the one put there since.) That
/// none has it isn't remembered, nor what was so of another search path.
#[test]
fn an_import_asks_once_where_a_package_lies() {
    use lean_obj::LString;
    use lean_types::init::prelude::{Name, NameApi as _};
    use lean_types::init::system::file_path::{FilePath, FilePathApi as _};
    use lean_types::{List, ListApi as _, OptionApi as _};
    use slean_lean::data::util::path::{find_olean_on, find_with_ext};
    let name = |m: &str| {
        m.split('.').fold(Name::anonymous(), |n, part| {
            Name::str(n, LString::new(part))
        })
    };
    let root = scratch("packages");
    let dirs = ["first", "second", "third"].map(|d| root.join(d));
    let path = |dirs: &[PathBuf]| {
        let dir = |d: &PathBuf| FilePath::mk(LString::new(d.to_str().unwrap()));
        List::from_vec(dirs.iter().map(dir).collect())
    };
    for d in &dirs {
        std::fs::create_dir_all(d).unwrap();
    }
    put(&dirs[2].join("P.olean"), b"");
    let found = |dirs: &[PathBuf], m: &str| {
        let olean = find_olean_on(&path(dirs), &name(m)).ok()?;
        Some(PathBuf::from(olean.to_string().as_str()))
    };
    in_session(|| {
        begin_import_in(dirs.to_vec());
        assert_eq!(found(&dirs, "P.A"), Some(dirs[2].join("P/A.olean")));
        assert_eq!(found(&dirs, "Q.A"), None);
        put(&dirs[0].join("P.olean"), b"");
        put(&dirs[1].join("Q.olean"), b"");
        // the import: the one that it was told, on each of its threads; and the package that nobody had, where it is now
        let session = lean_obj::session::current().unwrap();
        std::thread::scope(|s| {
            for _ in 0..4 {
                let (session, found, dirs) = (session.clone(), &found, &dirs);
                s.spawn(move || {
                    let there = session.run(|| found(dirs, "P.B.C")).unwrap();
                    assert_eq!(there, Some(dirs[2].join("P/B/C.olean")));
                });
            }
        });
        assert_eq!(found(&dirs, "Q.A"), Some(dirs[1].join("Q/A.olean")));
        // another search path of the same import, and the first one again
        assert_eq!(found(&dirs[..2], "P.A"), Some(dirs[0].join("P/A.olean")));
        assert_eq!(found(&dirs[1..], "P.A"), Some(dirs[2].join("P/A.olean")));
        // a program, and the next import
        let program = find_with_ext(path(&dirs), &LString::new("olean"), name("P.A")).unwrap();
        assert_eq!(
            program.get().unwrap().to_string().as_str(),
            dirs[0].join("P/A.olean").to_str().unwrap()
        );
        begin_import_in(dirs.to_vec());
        assert_eq!(found(&dirs, "P.A"), Some(dirs[0].join("P/A.olean")));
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
