//! Which of the files that hold a module is the module (spec 017 DEC-12, FR54, FR73), and what is read of
//! it there: its parts' identities, its content.

use slean_olean::image::{Image, Part};
use slean_olean::writer::{Child, Compactor, Node, ObjGraph};
use slean_pack::cdn::install::PACK_FILE;
use slean_pack::raw::Pack;
use slean_pack::{adapter, held, install, lake_traces, merge, records};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

fn tmp_dir(tag: &str) -> PathBuf {
    static NEXT: AtomicU64 = AtomicU64::new(0);
    let n = NEXT.fetch_add(1, Ordering::Relaxed);
    let d = std::env::temp_dir().join(format!("slean-held-{tag}-{}-{n}", std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).unwrap();
    d
}

/// Minimal `ModuleData` (Lean v4.36: imports, constNames, constants, extraConstNames, entries,
/// then `isModule`).
struct EmptyModule;

impl ObjGraph for EmptyModule {
    type Id = usize;
    fn node(&self, id: usize) -> slean_olean::Result<Node<'_, usize>> {
        Ok(match id {
            0 => {
                let (empty, tree) = (Child::Obj(1), Child::Obj(2));
                let fields = vec![empty, empty, empty, empty, empty, tree, tree];
                Node::Ctor {
                    tag: 0,
                    fields,
                    scalars: &[0; 8],
                }
            }
            1 => Node::Array(vec![]),
            2 => Node::Ctor {
                tag: 1,
                fields: vec![Child::Obj(3)],
                scalars: &[],
            },
            _ => Node::Ctor {
                tag: 1,
                fields: vec![Child::Scalar(1), Child::Obj(1)],
                scalars: &[],
            },
        })
    }
}

/// The pack of an empty module with key `dotted`, whose file `version` tells from its others.
fn module_pack(dotted: &str, version: u8) -> Vec<u8> {
    let bytes = Compactor::new(0x1000_0000)
        .write_part(
            &EmptyModule,
            Child::Obj(0),
            &format!("4.0.{version}"),
            slean_base::lean_release::GITHASH,
            slean_olean::header::FLAG_GMP,
            4,
        )
        .unwrap();
    let part = Part::from_vec(PathBuf::from(format!("{dotted}.olean")), bytes.clone());
    let img = Image::from_parts(vec![part.unwrap()]).unwrap();
    let hashes = records::part_hashes_record(&[(slean_base::part::Part::Olean, bytes)]);
    let hashes = adapter::part_hashes_section(hashes);
    adapter::module_pack(dotted, &img, None, vec![hashes]).unwrap()
}

/// Where the package `pkg` has its modules, in a new directory.
fn library(tag: &str) -> PathBuf {
    let lib = tmp_dir(tag).join("pkg/.lake/build/lib/lean");
    std::fs::create_dir_all(&lib).unwrap();
    lib
}

/// The modules' own packs `own` of the package's library `lib` in one pack there, as the CDN has them, and gone.
fn gathered(lib: &Path, own: &[&str]) -> PathBuf {
    let packs: Vec<Pack> = own
        .iter()
        .map(|f| Pack::of_bytes(std::fs::read(lib.join(f)).unwrap()).unwrap())
        .collect();
    let pack = lib.join(PACK_FILE);
    let package = lib.ancestors().nth(4).unwrap().file_name().unwrap();
    let package = package.to_str().unwrap();
    let raw = merge::packages_of(packs.iter().map(|p| (package, p))).unwrap();
    std::fs::write(&pack, raw).unwrap();
    for f in own {
        std::fs::remove_file(lib.join(f)).unwrap();
    }
    pack
}

/// spec 015 FR18, spec 017 FR54: what identifies a module in its own pack (`held::identity`) is another in the package's
/// pack that holds the module after.
#[test]
fn a_module_is_another_in_the_package_s_pack() {
    use slean_pack::held::{find, identity};
    let lib = library("held-part");
    std::fs::create_dir_all(lib.join("Pkg")).unwrap();
    for (name, n) in [("A", 1), ("B", 2)] {
        let raw = module_pack(&format!("Pkg.{name}"), n);
        std::fs::write(lib.join(format!("Pkg/{name}.slean")), raw).unwrap();
    }
    let identities = || ["Pkg.A", "Pkg.B"].map(|m| identity(&find(&lib, m).unwrap()).unwrap());
    let own = identities();
    gathered(&lib, &["Pkg/A.slean", "Pkg/B.slean"]);
    let package = identities();
    let all: std::collections::BTreeSet<_> = own.iter().chain(&package).collect();
    assert_eq!(all.len(), 4, "{own:?} {package:?}");
    let _ = std::fs::remove_dir_all(lib.ancestors().nth(5).unwrap());
}

/// spec 017 FR79, spec 035 FR22: a pack that an install brought holds the modules of several packages, and lies in the
/// directory of each: there it stands for that one's modules, and for no other's. One that doesn't say whose its modules are
/// is refused, and so is one in a directory that's no package's. Lean's own library is all of its directory.
///
/// (Until Dec 23, 2026 it stood for all of them in each: what had been built since in the package's own directory was never
/// looked at when another one's came first on the search path.)
#[test]
fn an_installed_pack_stands_for_the_modules_of_its_directory_s_package() {
    use slean_pack::held::{Found, Held, Now, has_directory, module_in, packages};
    let root = tmp_dir("several");
    let lib = |package: &str| root.join(package).join(".lake/build/lib/lean");
    let of = [("a", "A"), ("a", "A.M"), ("b", "B.M")];
    let packs = of.map(|(_, m)| Pack::of_bytes(module_pack(m, 1)).unwrap());
    let several = || of.iter().zip(&packs).map(|((of, _), p)| (*of, p));
    let raw = merge::packages_of(several()).unwrap();
    // (none of `c`'s, which another one of the packages requires)
    for package in ["a", "b", "c", "none"] {
        std::fs::create_dir_all(lib(package)).unwrap();
        std::fs::write(lib(package).join(PACK_FILE), &raw).unwrap();
    }
    let modules = |dir: &Path| -> Vec<String> {
        let here = packages(&Now, dir).map(|here| here.unwrap().modules().unwrap());
        here.flatten().collect()
    };
    for (dir, has) in [
        (lib("a"), &["A", "A.M"][..]),
        (lib("b"), &["B.M"]),
        (lib("c"), &[]),
    ] {
        assert_eq!(modules(&dir), has, "{dir:?}");
        for (row, (_, m)) in of.iter().enumerate() {
            let parts = slean_base::modname::split(m);
            let there = has.contains(m).then(|| {
                let held = Held::Package(dir.join(PACK_FILE), row as u32);
                assert_eq!(held::find(&dir, m).as_ref(), Some(&held));
                Found::Held(held)
            });
            assert_eq!(
                module_in(&Now, &dir, &parts).unwrap(),
                there,
                "{m} in {dir:?}"
            );
            let file = slean_base::modname::file(&dir, &parts, slean_base::part::Part::Olean);
            assert_eq!(adapter::held_part_pack(&file).is_some(), there.is_some());
        }
        for (name, below) in [("A", "A.M"), ("B", "B.M")] {
            let is = has_directory(&Now, &dir, name).unwrap();
            assert_eq!(is, has.contains(&below), "{name} in {dir:?}");
        }
    }
    // one that doesn't say it
    let unnamed = merge::package(&packs.iter().collect::<Vec<_>>()).unwrap();
    std::fs::write(lib("a").join(PACK_FILE), &unnamed).unwrap();
    let refused = module_in(&Now, &lib("a"), &["A"]).unwrap_err();
    assert_eq!(refused.path(), lib("a").join(PACK_FILE));
    assert_eq!(refused.of_pack(), Some(&slean_pack::raw::Error::NoPackage));
    assert_eq!(held::find(&lib("a"), "A"), None);
    // in a directory that's no package's, and in a link to one that is
    let plain = root.join("plain");
    std::fs::create_dir_all(&plain).unwrap();
    std::fs::write(plain.join(PACK_FILE), &raw).unwrap();
    let refused = module_in(&Now, &plain, &["A"]).unwrap_err();
    assert!(matches!(&*refused, install::Error::Place(p) if *p == plain.join(PACK_FILE)));
    // However the way there is written, and by a link: it's the package's whose directory it really is.
    for way in ["b//.lake", "b/./.lake", "b/.lake/../.lake", "a/../b/.lake"] {
        let lib = root.join(way).join("build/lib/lean");
        assert_eq!(modules(&lib), ["B.M"], "{way}");
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        symlink(lib("b"), root.join("link")).unwrap();
        assert_eq!(modules(&root.join("link")), ["B.M"]);
        std::fs::create_dir_all(root.join("packages")).unwrap();
        for name in ["packages/a", "packages/other"] {
            symlink(root.join("b"), root.join(name)).unwrap();
            assert_eq!(modules(&lib(name)), ["B.M"], "{name}");
        }
        std::fs::rename(root.join("b/.lake"), root.join("disk")).unwrap();
        symlink(root.join("disk"), root.join("b/.lake")).unwrap();
        assert_eq!(modules(&lib("b")), ["B.M"]);
    }
    // Lean's own library, wherever it is
    std::fs::remove_file(plain.join(PACK_FILE)).unwrap();
    std::fs::write(plain.join(install::CORE), &unnamed).unwrap();
    assert_eq!(modules(&plain), of.map(|(_, m)| m));
    let _ = std::fs::remove_dir_all(&root);
}

/// spec 017 FR45: modules whose names have a component with a `.` (`Fc.Arxiv.«2607.27197»`) or
/// of digits only (`Fc.ErdosProblems.«103»`) keep their names in a package's pack, each found by its key
/// in either spelling, and in their own packs, at their own paths (a key split at every `.` found no
/// `Fc.Arxiv.«2607.27197»`; a pack that stored `103` as a number had none that a reader asking for the
/// string found).
#[test]
fn modules_with_dots_and_digits_in_their_names_are_found() {
    use slean_base::modname;
    use slean_pack::held::{Held, find};
    let lib = library("guillemets");
    let dotted = modname::join(&["Fc", "Arxiv", "2607.27197"]);
    let digits = modname::join(&["Fc", "ErdosProblems", "103"]);
    assert_eq!(dotted, "Fc.Arxiv.«2607.27197»");
    let mut files = Vec::new();
    for (key, n) in [("Fc.Base", 1u8), (&digits, 2), (&dotted, 3)] {
        let own = modname::path(&lib, key, slean_base::part::Part::Slean);
        std::fs::create_dir_all(own.parent().unwrap()).unwrap();
        std::fs::write(&own, module_pack(key, n)).unwrap();
        assert_eq!(find(&lib, key), Some(Held::Own(own.clone())));
        files.push(own);
    }
    assert_eq!(files[2], lib.join("Fc/Arxiv/2607.27197.slean"));
    let own: Vec<&str> = files.iter().map(|f| f.to_str().unwrap()).collect();
    let package = gathered(&lib, &own);
    let pack = install::open(&package).unwrap();
    assert_eq!(
        adapter::module_names(&pack).unwrap(),
        ["Fc.Base", "Fc.ErdosProblems.103", "Fc.Arxiv.«2607.27197»"]
    );
    for (key, row) in [
        (&*dotted, 2),
        (&digits, 1),
        ("Fc.ErdosProblems.«103»", 1),
        ("Fc.Base", 0),
    ] {
        let there = Held::Package(package.clone(), row);
        assert_eq!(find(&lib, key), Some(there), "{key}");
    }
    assert_eq!(find(&lib, "Fc.Arxiv.2607.27197"), None);
    let _ = std::fs::remove_dir_all(lib.ancestors().nth(5).unwrap());
}

/// spec 017 FR48: a module is named by its content (Lake's hashes of its part files, `held::content`: what
/// a proof-term cache entry names an import by) where its own pack has it: the same in a file written
/// again. A package's pack names none, nor does a file that is no pack, or another than the one read there
/// (spec 017 FR74: by its file, not by its content id, which another's file may have).
#[test]
fn a_module_s_content_is_its_own_pack_s() {
    use slean_pack::held::content;
    let dir = library("content");
    let (a, mut b) = (module_pack("Pkg.A", 1), module_pack("Pkg.B", 2));
    b[48..80].copy_from_slice(&a[48..80]);
    let write = |name: &str, bytes: &[u8]| {
        std::fs::write(dir.join(name), bytes).unwrap();
        dir.join(name)
    };
    let (a_path, b_path) = (write("A.slean", &a), write("B.slean", &b));
    let key = |path: &Path| install::open(path).unwrap().key();
    assert_eq!(key(&a_path).content_id(), key(&b_path).content_id());
    assert_eq!(content(&a_path, key(&b_path)), None);
    let no_pack = write("other.slean", b"not a pack");
    assert_eq!(content(&no_pack, key(&b_path)), None);
    let own = content(&a_path, key(&a_path)).expect("a module's own pack");
    assert_eq!(own.name, "Pkg.A");
    assert!(!own.hashes.is_empty());
    let again = write("again.slean", &a);
    assert_ne!(key(&again), key(&a_path));
    assert_eq!(content(&again, key(&again)), Some(own.clone()));
    let other = content(&b_path, key(&b_path)).expect("another's");
    assert_ne!(other, own);
    let package = gathered(&dir, &["A.slean"]);
    assert_eq!(content(&package, key(&package)), None);
    let _ = std::fs::remove_dir_all(dir.ancestors().nth(5).unwrap());
}

/// spec 017 DEC-12: of the files holding a module, the last written is the module, for every reader:
/// its `.olean` files, else its own `.slean`, else its package's pack; and once its outputs are
/// removed to build it again, none is, its version in the package's pack neither.
#[test]
fn the_last_written_of_a_module_s_files_is_the_module() {
    use slean_pack::held::{Found, Held, Now, module_in};
    let lib = library("order");
    std::fs::create_dir_all(lib.join("P")).unwrap();
    for (dotted, file) in [("P.M", "P/M.slean"), ("P.N", "P/N.slean")] {
        let raw = module_pack(dotted, 1);
        std::fs::write(lib.join(file), raw).unwrap();
    }
    let package = gathered(&lib, &["P/M.slean", "P/N.slean"]);
    let (olean, own) = (lib.join("P/M.olean"), lib.join("P/M.slean"));
    let found = |want: Option<Found>| {
        assert_eq!(module_in(&Now, &lib, &["P", "M"]).unwrap(), want);
        let held = match want {
            Some(Found::Held(held)) => Some(held),
            _ => None,
        };
        let part = adapter::held_part_pack(&olean);
        assert_eq!(part.as_deref(), held.as_ref().map(|h| h.path()));
        assert_eq!(held::find(&lib, "P.M"), held);
    };
    found(Some(Found::Held(Held::Package(package.clone(), 0))));
    held::hide(&lib, "P.M").unwrap();
    found(None);
    assert_eq!(held::find(&lib, "P.N"), Some(Held::Package(package, 1)));
    let again = module_pack("P.M", 2);
    std::fs::write(&own, again).unwrap();
    found(Some(Found::Held(Held::Own(own))));
    std::fs::write(&olean, b"stock Lean's").unwrap();
    found(Some(Found::Files(olean.clone())));
    // Nothing is left for a module no package pack holds.
    held::hide(&lib, "P.Q").unwrap();
    assert!(!lib.join("P/Q.slean").exists());
    let _ = std::fs::remove_dir_all(lib.ancestors().nth(5).unwrap());
}

/// `raw`, as if a slean with another number had made it (spec 017 FR73).
fn as_another(raw: &[u8]) -> Vec<u8> {
    let mut b = raw.to_vec();
    b[slean_pack::format::MADE_AT] ^= 1;
    b
}

/// spec 017 FR73: a module that a slean with another number made is none to Lake, its records included,
/// and one that can't be read to every reader, until it is built again; a package's pack of another number
/// holds no module.
#[test]
fn a_module_of_another_number_is_built_again() {
    use slean_pack::held::{Found, Held, Now, module_in};
    let build = tmp_dir("another").join(".lake/build");
    let lib = build.join("lib/lean");
    std::fs::create_dir_all(lib.join("P")).unwrap();
    let (own, trace) = (lib.join("P/M.slean"), lib.join("P/M.trace"));
    let raw = module_pack("P.M", 1);
    std::fs::write(&own, &raw).unwrap();
    assert!(lake_traces::put(&trace, b"{}"));
    let ours = std::fs::read(&own).unwrap();
    std::fs::write(&own, as_another(&ours)).unwrap();
    assert_eq!(held::find(&lib, "P.M"), None);
    let there = module_in(&Now, &lib, &["P", "M"]).unwrap();
    assert_eq!(there, Some(Found::Other(own.clone())));
    assert!(install::open(&own).is_err());
    assert!(!lake_traces::put(&trace, b"{}"));
    assert!(lake_traces::another_s(&trace) && lake_traces::get(&trace).is_none());
    assert!(lake_traces::get_now(&trace).is_none());
    // Built again.
    std::fs::write(&own, &ours).unwrap();
    assert!(lake_traces::put(&trace, b"{}") && !lake_traces::another_s(&trace));
    assert_eq!(held::find(&lib, "P.M"), Some(Held::Own(own)));
    // In a package's pack: no module, and whoever asks for one is told which file may have it.
    let pack = gathered(&lib, &["P/M.slean"]);
    let there = Held::Package(pack.clone(), 0);
    assert_eq!(held::find(&lib, "P.M"), Some(there));
    assert_eq!(held::another_s_package(&lib), None);
    let merged = std::fs::read(&pack).unwrap();
    std::fs::write(&pack, as_another(&merged)).unwrap();
    assert_eq!(held::find(&lib, "P.M"), None);
    assert_eq!(held::another_s_package(&lib), Some(pack));
    let _ = std::fs::remove_dir_all(build);
}

/// spec 017 FR73: a pack that another slean made of a whole package goes. What an install left, a pack of this slean's
/// and a module's own of another number stay.
#[test]
fn a_package_s_pack_of_another_number_goes() {
    let lib = library("leftover");
    std::fs::create_dir_all(lib.join("P")).unwrap();
    std::fs::write(lib.join("P/M.slean"), module_pack("P.M", 1)).unwrap();
    let installed = gathered(&lib, &["P/M.slean"]);
    let package = std::fs::read(&installed).unwrap();
    let [others, ours, own] =
        ["P.package.slean", "Q.package.slean", "Q.slean"].map(|f| lib.join(f));
    std::fs::write(&installed, as_another(&package)).unwrap();
    std::fs::write(&others, as_another(&package)).unwrap();
    std::fs::write(&ours, &package).unwrap();
    std::fs::write(&own, as_another(&module_pack("Q", 1))).unwrap();
    slean_pack::held::remove_others(&lib);
    assert!(!others.exists());
    assert!(installed.exists() && ours.exists() && own.exists());
    let _ = std::fs::remove_dir_all(lib.ancestors().nth(5).unwrap());
}

/// spec 017 FR73: a package's build directory is out of date when the pack an install left there is
/// another slean's, else when the first module is; one that stock Lean built never is.
#[test]
fn a_package_of_another_number_is_out_of_date() {
    use slean_pack::cdn::install::outdated;
    let build = tmp_dir("outdated");
    let lib = build.join("lib/lean");
    assert!(!outdated(&build), "nothing there");
    std::fs::create_dir_all(lib.join("P/Q")).unwrap();
    assert!(!outdated(&build), "no module");
    let raw = module_pack("P.Q.M", 1);
    let own = lib.join("P/Q/M.slean");
    std::fs::write(&own, &raw).unwrap();
    assert!(!outdated(&build));
    std::fs::write(&own, as_another(&raw)).unwrap();
    assert!(outdated(&build));
    // (hidden, and the next one decides)
    std::fs::write(lib.join("P/Q/L.slean"), b"").unwrap();
    assert!(outdated(&build));
    let (olean, trace) = (lib.join("P/Q/A.olean"), lib.join("P/Q/A.trace"));
    std::fs::write(&olean, b"olean").unwrap();
    assert!(!outdated(&build), "an .olean without a trace");
    std::fs::write(&trace, "{\"depHash\": \"0\"}").unwrap();
    assert!(!outdated(&build), "stock Lean's");
    let ours = slean_base::made::trace_start();
    std::fs::write(&trace, format!("{ours}\"depHash\": \"0\"}}")).unwrap();
    assert!(!outdated(&build));
    let another = ours.replace(&slean_base::made::hex(), "0");
    std::fs::write(&trace, format!("{another}\"depHash\": \"0\"}}")).unwrap();
    assert!(outdated(&build));
    let installed = lib.join(PACK_FILE);
    std::fs::write(&installed, &raw).unwrap();
    assert!(!outdated(&build));
    std::fs::write(&installed, as_another(&raw)).unwrap();
    assert!(outdated(&build));
    let _ = std::fs::remove_dir_all(&build);
}

/// spec 017 DEC-12: a build of stock Lake's that failed on a module a pack holds is told by the
/// setup file it wrote, newer than the pack, until a build finds the pack's version up to date. An
/// installed setup file, as old as the publisher's build, tells nothing.
#[test]
fn a_build_stock_lake_failed_is_told_by_its_setup_file() {
    use slean_pack::held::{settle, tried_since};
    let build = tmp_dir("tried");
    let (olean, pack) = (
        build.join("lib/lean/P/M.olean"),
        build.join("lib/lean/P/M.slean"),
    );
    let setup = build.join("ir/P/M.setup.json");
    for f in [&pack, &setup] {
        std::fs::create_dir_all(f.parent().unwrap()).unwrap();
    }
    std::fs::write(&pack, module_pack("P.M", 1)).unwrap();
    assert!(!tried_since(&olean, &pack), "no setup file");
    std::fs::write(&setup, "{}").unwrap();
    let written = std::fs::metadata(&pack).unwrap().modified().unwrap();
    let wrote_setup = |at| {
        let f = std::fs::File::options().append(true).open(&setup).unwrap();
        f.set_modified(at).unwrap();
    };
    let day = std::time::Duration::from_secs(86400);
    wrote_setup(written - day);
    assert!(!tried_since(&olean, &pack), "an install's");
    wrote_setup(written + day);
    assert!(tried_since(&olean, &pack));
    settle(&olean, &pack).unwrap();
    assert!(!tried_since(&olean, &pack), "settled");
    assert_eq!(std::fs::read(&setup).unwrap(), b"{}");
    let _ = std::fs::remove_dir_all(&build);
}

/// spec 031 FR106: a `lake build` that asks about a module's setup file says so, and that it changed its time. (The record of
/// an earlier build held after stock Lake had failed on the module, so nothing was settled: `lake build` said it was done,
/// and `lean` that the module had no object file.)
#[test]
fn what_a_setup_file_says_is_observed() {
    use slean_base::observe::{self, Event};
    use std::sync::Mutex;
    static SEEN: Mutex<Vec<(&str, PathBuf)>> = Mutex::new(Vec::new());
    fn see(e: &Event<'_>) {
        let (what, path) = match e {
            Event::Stat { path, .. } => ("asked", path),
            Event::Mutate { what, path, .. } => (*what, path),
            _ => return,
        };
        let path = PathBuf::from(String::from_utf8_lossy(path).into_owned());
        SEEN.lock().unwrap().push((what, path));
    }
    let build = tmp_dir("observed");
    let (olean, pack) = (
        build.join("lib/lean/P/M.olean"),
        build.join("lib/lean/P/M.slean"),
    );
    let setup = build.join("ir/P/M.setup.json");
    for f in [&pack, &setup] {
        std::fs::create_dir_all(f.parent().unwrap()).unwrap();
        std::fs::write(f, "{}").unwrap();
    }
    let day = std::time::Duration::from_secs(86400);
    let later = std::time::SystemTime::now() + day;
    // (Written a moment after the pack, it's no newer than the pack only if no tick of the clock lay between them.)
    let f = std::fs::File::options().append(true).open(&setup).unwrap();
    f.set_modified(later - 2 * day).unwrap();
    let of_setup = || {
        let mut seen = std::mem::take(&mut *SEEN.lock().unwrap());
        seen.retain(|(_, p)| *p == setup);
        seen.into_iter().map(|(what, _)| what).collect::<Vec<_>>()
    };
    observe::set_hook(see);
    observe::set_on(true);
    slean_pack::held::settle(&olean, &pack).unwrap();
    assert_eq!(of_setup(), ["asked"]);
    f.set_modified(later).unwrap();
    slean_pack::held::settle(&olean, &pack).unwrap();
    observe::set_on(false);
    assert_eq!(of_setup(), ["asked", "touch"]);
    let _ = std::fs::remove_dir_all(&build);
}
