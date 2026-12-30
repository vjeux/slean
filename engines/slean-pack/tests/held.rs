//! Which of the files that hold a module is the module (spec 017 DEC-12, FR54, FR73), and what is read of
//! it there: its parts' identities, its content.

use slean_base::name;
use slean_base::names::{self, Name};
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

/// The pack of an empty module, whose file `version` tells from its others.
fn module_pack(module: impl Into<Name>, version: u8) -> Vec<u8> {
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
    let part = Part::from_vec(PathBuf::from("M.olean"), bytes.clone());
    let img = Image::from_parts(vec![part.unwrap()]).unwrap();
    let hashes = records::part_hashes_record(&[(slean_base::part::Part::Olean, bytes)]);
    let hashes = adapter::part_hashes_section(hashes);
    adapter::module_pack(&module.into(), &img, None, vec![hashes]).unwrap()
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
        let module = Name::from(name!("Pkg")).with(names::Part::Str(name));
        let raw = module_pack(module, n);
        std::fs::write(lib.join(format!("Pkg/{name}.slean")), raw).unwrap();
    }
    let modules = [name!("Pkg.A"), name!("Pkg.B")];
    let identities = || modules.map(|m| identity(&find(&lib, &m.into()).unwrap()).unwrap());
    let own = identities();
    gathered(&lib, &["Pkg/A.slean", "Pkg/B.slean"]);
    let package = identities();
    let all: std::collections::BTreeSet<_> = own.iter().chain(&package).collect();
    assert_eq!(all.len(), 4, "{own:?} {package:?}");
    let _ = std::fs::remove_dir_all(lib.ancestors().nth(5).unwrap());
}

/// spec 017 FR79: a search path that many modules are looked for on asks once in which directory a package lies.
#[test]
fn a_search_path_asks_once_where_a_package_lies() {
    use slean_base::sync::Arc;
    use slean_pack::held::{Found, Is, Now, SearchPath, Unread, View};
    struct Counted(AtomicU64);
    impl Counted {
        fn one(&self) -> Now {
            self.0.fetch_add(1, Ordering::Relaxed);
            Now
        }
    }
    impl View for Counted {
        fn exists(&self, path: &Path) -> bool {
            self.one().exists(path)
        }
        fn is_dir(&self, path: &Path) -> bool {
            self.one().is_dir(path)
        }
        fn is(&self, path: &Path) -> Is {
            self.one().is(path)
        }
        fn pack(&self, path: &Path) -> Result<Arc<Pack>, Unread> {
            self.one().pack(path)
        }
        fn real(&self, path: &Path) -> Option<PathBuf> {
            self.one().real(path)
        }
        fn start(&self, path: &Path) -> Option<Vec<u8>> {
            self.one().start(path)
        }
        fn says_another(&self, path: &Path) -> Option<bool> {
            self.one().says_another(path)
        }
    }
    let libs = ["first", "second", "third"].map(library);
    std::fs::create_dir_all(libs[2].join("P/Q")).unwrap();
    let olean = |m: &str| libs[2].join("P").join(format!("{m}.olean"));
    for m in ["A", "B", "Q/C"] {
        std::fs::write(olean(m), "").unwrap();
    }
    let asked = Counted(AtomicU64::new(0));
    let path = SearchPath::new(&asked, libs.to_vec());
    let module = |module: Name| {
        (
            path.module(&module).unwrap(),
            asked.0.swap(0, Ordering::Relaxed),
        )
    };
    let files = |m: &str| Some(Found::Files(olean(m)));
    let (a, first) = module(name!("P.A").into());
    assert_eq!(a, files("A"));
    assert!(first > 3, "three directories: {first}");
    // (its file, and whether Lake left a trace beside it)
    assert_eq!(module(name!("P.B").into()), (files("B"), 2));
    assert_eq!(module(name!("P.Q.C").into()), (files("Q/C"), 2));
    // no such package: asked once too
    assert_eq!(module(name!("R.A").into()).0, None);
    assert_eq!(module(name!("R.B").into()), (None, 0));
    assert_eq!(module(Name::ANONYMOUS), (None, 0));
    for lib in &libs {
        let _ = std::fs::remove_dir_all(lib.ancestors().nth(5).unwrap());
    }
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
    let of = [
        ("a", name!("A")),
        ("a", name!("A.M")),
        ("b", name!("B.M")),
        ("n", name!("«5».M")),
    ];
    let packs = of.map(|(_, m)| Pack::of_bytes(module_pack(m, 1)).unwrap());
    let several = || of.iter().zip(&packs).map(|((of, _), p)| (*of, p));
    let raw = merge::packages_of(several()).unwrap();
    // (none of `c`'s, which another one of the packages requires)
    for package in ["a", "b", "c", "n", "none"] {
        std::fs::create_dir_all(lib(package)).unwrap();
        std::fs::write(lib(package).join(PACK_FILE), &raw).unwrap();
    }
    let modules = |dir: &Path| -> Vec<Name> {
        let here = packages(&Now, dir).map(|here| here.unwrap().modules(&Now).unwrap());
        here.flatten().collect()
    };
    for (dir, has) in [
        (lib("a"), &[name!("A"), name!("A.M")][..]),
        (lib("b"), &[name!("B.M")]),
        (lib("c"), &[]),
    ] {
        let has: Vec<Name> = has.iter().map(|m| (*m).into()).collect();
        assert_eq!(modules(&dir), has, "{dir:?}");
        for (row, (_, m)) in of.iter().enumerate() {
            let m: Name = (*m).into();
            let there = has.contains(&m).then(|| {
                let held = Held::Package(dir.join(PACK_FILE), row as u32);
                assert_eq!(held::find(&dir, &m).as_ref(), Some(&held));
                Found::Held(held)
            });
            assert_eq!(module_in(&Now, &dir, &m).unwrap(), there, "{m} in {dir:?}");
            let file = slean_base::modname::path(&dir, &m, slean_base::part::Part::Olean);
            assert_eq!(adapter::held_part_pack(&file).is_some(), there.is_some());
        }
        for (name, below) in [("A", name!("A.M")), ("B", name!("B.M"))] {
            let is = has_directory(&Now, &dir, names::Part::Str(name)).unwrap();
            assert_eq!(is, has.contains(&below.into()), "{name} in {dir:?}");
        }
    }
    // Whether each of them is what the pack holds: none is once there's a file of its own, whoever's it is, but for those of another package's.
    let id = slean_base::hash::hex(&Pack::of_bytes(raw.clone()).unwrap().content_id);
    let is_whole = |package: &str| held::is_as_installed(&lib(package), &id[..32]);
    assert!(is_whole("a") && is_whole("b"));
    assert!(!held::is_as_installed(&lib("a"), &"0".repeat(32)) && !is_whole("no such package"));
    for own in ["A/M.olean", "A/M.slean", "A.olean"] {
        let file = lib("a").join(own);
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        std::fs::write(&file, "").unwrap();
        assert!(!is_whole("a") && is_whole("b"), "{own}");
        std::fs::remove_file(&file).unwrap();
        assert!(is_whole("a"), "{own}");
    }
    std::fs::create_dir_all(lib("a").join("B")).unwrap();
    std::fs::write(lib("a").join("B/M.olean"), "").unwrap();
    assert!(is_whole("a"));
    std::fs::remove_dir_all(lib("a").join("B")).unwrap();
    // (a number has the files that the text of it has, and a string that is no text none that a pack stands for)
    let n = [lib("n")];
    let is_there = |module: &[names::Part<'_>]| {
        let module: Name = module.iter().copied().collect();
        let there = held::SearchPath::new(&Now, n.to_vec()).module(&module);
        there.unwrap().is_some()
    };
    let m = names::Part::Str("M");
    assert!(is_there(&[names::Part::Str("5"), m]));
    assert!(is_there(&[names::Part::Num(5), m]));
    assert!(!is_there(&[names::Part::Num(6), m]));
    assert!(!is_there(&[names::Part::of_bytes(b"\xff"), m]));
    // one that doesn't say it
    let unnamed = merge::package(&packs.iter().collect::<Vec<_>>()).unwrap();
    std::fs::write(lib("a").join(PACK_FILE), &unnamed).unwrap();
    let refused = module_in(&Now, &lib("a"), &name!("A").into()).unwrap_err();
    assert_eq!(refused.path(), lib("a").join(PACK_FILE));
    assert_eq!(refused.of_pack(), Some(&slean_pack::raw::Error::NoPackage));
    assert_eq!(held::find(&lib("a"), &name!("A").into()), None);
    // in a directory that's no package's, and in a link to one that is
    let plain = root.join("plain");
    std::fs::create_dir_all(&plain).unwrap();
    std::fs::write(plain.join(PACK_FILE), &raw).unwrap();
    let refused = module_in(&Now, &plain, &name!("A").into()).unwrap_err();
    assert!(matches!(&*refused, install::Error::Place(p) if *p == plain.join(PACK_FILE)));
    let of_b = [Name::from(name!("B.M"))];
    // However the way there is written, and by a link: it's the package's whose directory it really is.
    for way in ["b//.lake", "b/./.lake", "b/.lake/../.lake", "a/../b/.lake"] {
        let lib = root.join(way).join("build/lib/lean");
        assert_eq!(modules(&lib), of_b, "{way}");
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        symlink(lib("b"), root.join("link")).unwrap();
        assert_eq!(modules(&root.join("link")), of_b);
        std::fs::create_dir_all(root.join("packages")).unwrap();
        for name in ["packages/a", "packages/other"] {
            symlink(root.join("b"), root.join(name)).unwrap();
            assert_eq!(modules(&lib(name)), of_b, "{name}");
        }
        std::fs::rename(root.join("b/.lake"), root.join("disk")).unwrap();
        symlink(root.join("disk"), root.join("b/.lake")).unwrap();
        assert_eq!(modules(&lib("b")), of_b);
    }
    // Lean's own library, wherever it is
    std::fs::remove_file(plain.join(PACK_FILE)).unwrap();
    std::fs::write(plain.join(install::CORE), &unnamed).unwrap();
    assert_eq!(modules(&plain), of.map(|(_, m)| m.into()));
    let _ = std::fs::remove_dir_all(&root);
}

/// spec 017 FR45: Lean's own library has in each directory what its modules' files would make there, once, by whatever name
/// the toolchain is reached; a path that no module's file has is nothing there, and neither is a package's directory, where
/// the same pack stands for its modules.
#[test]
fn lean_s_own_library_has_directories() {
    use slean_pack::adapter::{InLibrary, in_library};
    let root = tmp_dir("directories");
    let names = [
        name!("Init"),
        name!("Init.Data.List"),
        name!("Init.Data.List.Basic"),
        name!("Lake.Config"),
    ];
    let packs = names.into_iter().zip(1u8..);
    let packs: Vec<Pack> = packs
        .map(|(m, n)| Pack::of_bytes(module_pack(m, n)).unwrap())
        .collect();
    let whole = merge::package(&packs.iter().collect::<Vec<_>>()).unwrap();
    let lib = root.join("toolchain/lib/lean");
    std::fs::create_dir_all(&lib).unwrap();
    std::fs::write(lib.join(install::CORE), &whole).unwrap();
    let is = |path: &str| {
        let (pack, is) = in_library(&lib.join(path))?;
        assert_eq!(pack, lib.join(install::CORE), "{path}");
        Some(is)
    };
    // (a directory's name ends in `/` here)
    let has = |names: &[&str]| {
        let of = |n: &&str| (n.trim_end_matches('/').to_owned(), n.ends_with('/'));
        Some(InLibrary::Directory(names.iter().map(of).collect()))
    };
    assert_eq!(is(""), has(&["Init/", "Init.olean", "Lake/"]));
    assert_eq!(is("Init"), has(&["Data/"]));
    assert_eq!(is("Init/Data/"), has(&["List/", "List.olean"]));
    assert_eq!(is("Init/Data/List"), has(&["Basic.olean"]));
    assert_eq!(is("Lake"), has(&["Config.olean"]));
    assert_eq!(is("Init.olean"), Some(InLibrary::File));
    assert_eq!(is("Init/Data/List/Basic.olean"), Some(InLibrary::File));
    for none in [
        "Data",
        "Init/Nope",
        "Init/Data/List/Basic",
        "Init.ilean",
        "Lake.olean",
        "core.slean",
        "Init.olean/x",
    ] {
        assert_eq!(is(none), None, "{none}");
    }
    let package = root.join("p/.lake/build/lib/lean");
    std::fs::create_dir_all(&package).unwrap();
    std::fs::write(package.join(PACK_FILE), &whole).unwrap();
    assert_eq!(in_library(&package.join("Init")), None);
    let _ = std::fs::remove_dir_all(&root);
}

/// spec 017 FR45: modules whose names have a component with a `.` (`Fc.Arxiv.«2607.27197»`) or
/// of digits only (`Fc.ErdosProblems.«103»`) keep their names in a package's pack, and in their own packs, at their own
/// paths. A name with the number 103 has the same files, so it finds the same module; one of more parts has others.
/// (A key split at every `.` found no `Fc.Arxiv.«2607.27197»`; a pack that stored `103` as a number had none that a reader
/// asking for the string found.)
#[test]
fn modules_with_dots_and_digits_in_their_names_are_found() {
    use slean_base::modname;
    use slean_pack::held::{Held, find};
    let lib = library("guillemets");
    let base: Name = name!("Fc.Base").into();
    let digits: Name = name!("Fc.ErdosProblems.«103»").into();
    let dotted = Name::from(name!("Fc.Arxiv")).with(names::Part::Str("2607.27197"));
    let modules = [base, digits, dotted];
    let mut files = Vec::new();
    for (module, n) in modules.iter().zip(1u8..) {
        let own = modname::path(&lib, module, slean_base::part::Part::Slean);
        std::fs::create_dir_all(own.parent().unwrap()).unwrap();
        std::fs::write(&own, module_pack(module.clone(), n)).unwrap();
        assert_eq!(find(&lib, module), Some(Held::Own(own.clone())));
        files.push(own);
    }
    assert_eq!(files[2], lib.join("Fc/Arxiv/2607.27197.slean"));
    let own: Vec<&str> = files.iter().map(|f| f.to_str().unwrap()).collect();
    let package = gathered(&lib, &own);
    let pack = install::open(&package).unwrap();
    assert_eq!(adapter::module_names(&pack).unwrap(), modules);
    let number = Name::from(name!("Fc.ErdosProblems")).with(names::Part::Num(103));
    assert_ne!(number, modules[1]);
    for (module, row) in modules.iter().zip(0..).chain([(&number, 1)]) {
        let there = Held::Package(package.clone(), row);
        assert_eq!(find(&lib, module), Some(there), "{module:?}");
    }
    let of_more_parts: Name = names::printed("Fc.Arxiv.2607.27197").collect();
    assert_eq!(find(&lib, &of_more_parts), None);
    let _ = std::fs::remove_dir_all(lib.ancestors().nth(5).unwrap());
}

/// spec 017 FR48: a module is named by its content (Lake's hashes of its part files, `held::content`: what
/// a proof-term cache entry names an import by) where its own pack has it: the same in a file written
/// again. A package's pack names none, nor does a file that is no pack, or another than the one read there
/// (spec 017 FR74: by its file, not by its content id, which a copy of it has too).
#[test]
fn a_module_s_content_is_its_own_pack_s() {
    use slean_pack::held::content;
    let dir = library("content");
    let (a, b) = (
        module_pack(name!("Pkg.A"), 1),
        module_pack(name!("Pkg.B"), 2),
    );
    let write = |name: &str, bytes: &[u8]| {
        std::fs::write(dir.join(name), bytes).unwrap();
        dir.join(name)
    };
    let (a_path, b_path) = (write("A.slean", &a), write("B.slean", &b));
    let key = |path: &Path| install::open(path).unwrap().key();
    assert_eq!(content(&a_path, key(&b_path)), None);
    let no_pack = write("other.slean", b"not a pack");
    assert_eq!(content(&no_pack, key(&b_path)), None);
    let own = content(&a_path, key(&a_path)).expect("a module's own pack");
    assert_eq!(own.name, name!("Pkg.A").into());
    assert!(!own.hashes.is_empty());
    let again = write("again.slean", &a);
    assert_eq!(key(&again).content_id(), key(&a_path).content_id());
    assert_ne!(key(&again), key(&a_path));
    assert_eq!(content(&a_path, key(&again)), None);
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
    for (module, file) in [(name!("P.M"), "P/M.slean"), (name!("P.N"), "P/N.slean")] {
        let raw = module_pack(module, 1);
        std::fs::write(lib.join(file), raw).unwrap();
    }
    let package = gathered(&lib, &["P/M.slean", "P/N.slean"]);
    let (olean, own) = (lib.join("P/M.olean"), lib.join("P/M.slean"));
    let found = |want: Option<Found>| {
        assert_eq!(module_in(&Now, &lib, &name!("P.M").into()).unwrap(), want);
        let held = match want {
            Some(Found::Held(held)) => Some(held),
            _ => None,
        };
        let part = adapter::held_part_pack(&olean);
        assert_eq!(part.as_deref(), held.as_ref().map(|h| h.path()));
        assert_eq!(held::find(&lib, &name!("P.M").into()), held);
    };
    found(Some(Found::Held(Held::Package(package.clone(), 0))));
    held::hide(&lib, &name!("P.M").into()).unwrap();
    found(None);
    let other = held::find(&lib, &name!("P.N").into());
    assert_eq!(other, Some(Held::Package(package, 1)));
    let again = module_pack(name!("P.M"), 2);
    std::fs::write(&own, again).unwrap();
    found(Some(Found::Held(Held::Own(own))));
    std::fs::write(&olean, b"stock Lean's").unwrap();
    found(Some(Found::Files(olean.clone())));
    // Nothing is left for a module no package pack holds.
    held::hide(&lib, &name!("P.Q").into()).unwrap();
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
    let module: Name = name!("P.M").into();
    let raw = module_pack(module.clone(), 1);
    std::fs::write(&own, &raw).unwrap();
    assert!(lake_traces::put(&trace, b"{}"));
    let ours = std::fs::read(&own).unwrap();
    std::fs::write(&own, as_another(&ours)).unwrap();
    assert_eq!(held::find(&lib, &module), None);
    let there = module_in(&Now, &lib, &module).unwrap();
    assert_eq!(there, Some(Found::Other(own.clone())));
    assert!(install::open(&own).is_err());
    assert!(!lake_traces::put(&trace, b"{}"));
    assert!(lake_traces::another_s(&trace) && lake_traces::get(&trace).is_none());
    assert!(lake_traces::get_now(&trace).is_none());
    // Built again.
    std::fs::write(&own, &ours).unwrap();
    assert!(lake_traces::put(&trace, b"{}") && !lake_traces::another_s(&trace));
    assert_eq!(held::find(&lib, &module), Some(Held::Own(own)));
    // In a package's pack: no module, and whoever asks for one is told which file may have it.
    let pack = gathered(&lib, &["P/M.slean"]);
    let there = Held::Package(pack.clone(), 0);
    assert_eq!(held::find(&lib, &module), Some(there));
    assert_eq!(held::another_s_package(&lib), None);
    let merged = std::fs::read(&pack).unwrap();
    std::fs::write(&pack, as_another(&merged)).unwrap();
    assert_eq!(held::find(&lib, &module), None);
    assert_eq!(held::another_s_package(&lib), Some(pack));
    let _ = std::fs::remove_dir_all(build);
}

/// spec 017 FR73: a module kept as `.olean` files, which have no place for the number, is another slean's where Lake's trace beside them says
/// so, for every reader. Stock Lean's, this slean's, and one without a trace are read; a trace that can't be read says nothing.
#[test]
fn a_module_in_files_is_another_s_by_its_trace() {
    use slean_pack::held::{Found, Now, Observed, module_in};
    let lib = library("another-s-files");
    std::fs::create_dir_all(lib.join("P")).unwrap();
    let (olean, trace) = (lib.join("P/M.olean"), lib.join("P/M.trace"));
    let module: Name = name!("P.M").into();
    std::fs::write(&olean, b"").unwrap();
    let ours = slean_base::made::signed("{\"depHash\": \"0\"}");
    let another = ours.replace(&slean_base::made::hex(), "0123");
    // (what a slean from before there was a number had there: the command that Lake logs, wherever it stands)
    let older = format!(
        "{{\"inputs\": \"{}\", \"log\": \"SLEAN_INTERNAL_X=1 lean M.lean\"}}",
        "x".repeat(10_000)
    );
    let older = older.replace("\"SLEAN_", "\" SLEAN_");
    let cases: [(Option<&[u8]>, bool); 6] = [
        (None, false),
        (Some(ours.as_bytes()), false),
        (Some(b"{\"depHash\": \"0\"}"), false),
        (Some(another.as_bytes()), true),
        (Some(older.as_bytes()), true),
        (Some(b"\xff\xfe"), false),
    ];
    for (k, (says, is_another_s)) in cases.into_iter().enumerate() {
        match says {
            Some(says) => std::fs::write(&trace, says).unwrap(),
            None => assert!(!trace.exists()),
        }
        let want = match is_another_s {
            true => Found::Other(olean.clone()),
            false => Found::Files(olean.clone()),
        };
        let now = module_in(&Now, &lib, &module).unwrap();
        assert_eq!(now, Some(want.clone()), "case {k}");
        let observed = module_in(&Observed, &lib, &module).unwrap();
        assert_eq!(observed, Some(want), "case {k}");
    }
    let _ = std::fs::remove_dir_all(lib.ancestors().nth(5).unwrap());
}

/// spec 017 FR73: a pack that another slean made of a whole package goes. What an install left, a pack of this slean's
/// and a module's own of another number stay.
#[test]
fn a_package_s_pack_of_another_number_goes() {
    let lib = library("leftover");
    std::fs::create_dir_all(lib.join("P")).unwrap();
    std::fs::write(lib.join("P/M.slean"), module_pack(name!("P.M"), 1)).unwrap();
    let installed = gathered(&lib, &["P/M.slean"]);
    let package = std::fs::read(&installed).unwrap();
    let [others, ours, own] =
        ["P.package.slean", "Q.package.slean", "Q.slean"].map(|f| lib.join(f));
    std::fs::write(&installed, as_another(&package)).unwrap();
    std::fs::write(&others, as_another(&package)).unwrap();
    std::fs::write(&ours, &package).unwrap();
    std::fs::write(&own, as_another(&module_pack(name!("Q"), 1))).unwrap();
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
    let raw = module_pack(name!("P.Q.M"), 1);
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

/// spec 017 FR81: a module that stock Lake took over since a pack of it was written, and left without `.olean` files, is no
/// pack's, for every reader. What says so are the files that stock Lake writes, its setup file and its trace, whatever their
/// times: slean's Lake signs its own.
#[test]
fn a_module_that_stock_lake_took_over_is_no_pack_s() {
    use slean_pack::held::{Found, Held, Now, Observed, find, module_in, setup_at};
    let (signed, stocks) = (
        slean_base::made::signed("{\"name\": \"P.M\"}"),
        "{\"name\": \"P.M\"}",
    );
    let module: Name = name!("P.M").into();
    let put = |file: &Path, text: &str| {
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        std::fs::write(file, text).unwrap();
        // (as an unpacked archive may leave it, older than all else)
        let f = std::fs::File::options().append(true).open(file).unwrap();
        f.set_modified(std::time::UNIX_EPOCH).unwrap();
    };
    for package in [false, true] {
        let lib = library("taken-over");
        let build = lib.ancestors().nth(2).unwrap();
        let (olean, own) = (lib.join("P/M.olean"), lib.join("P/M.slean"));
        std::fs::create_dir_all(own.parent().unwrap()).unwrap();
        std::fs::write(&own, module_pack(module.clone(), 1)).unwrap();
        let there = match package {
            true => Held::Package(gathered(&lib, &["P/M.slean"]), 0),
            false => Held::Own(own.clone()),
        };
        let found = |want: Option<Found>, why: &str| {
            assert_eq!(module_in(&Now, &lib, &module).unwrap(), want, "{why}");
            assert_eq!(module_in(&Observed, &lib, &module).unwrap(), want, "{why}");
            let held = match want {
                Some(Found::Held(held)) => Some(held),
                _ => None,
            };
            let part = adapter::held_part_pack(&olean);
            assert_eq!(part.as_deref(), held.as_ref().map(|h| h.path()), "{why}");
            assert_eq!(find(&lib, &module), held, "{why}");
        };
        let is = |its: bool, why: &str| found(its.then(|| Found::Held(there.clone())), why);
        let (trace, setup) = (lib.join("P/M.trace"), build.join("ir/P/M.setup.json"));
        for file in [&trace, &setup] {
            is(true, "neither file");
            put(file, &signed);
            is(true, "slean's Lake's");
            for text in [stocks, "", "{\"slean\""] {
                put(file, text);
                is(false, "stock Lake's");
            }
            // (who can read every file, root, finds out whose it is)
            #[cfg(unix)]
            {
                use std::os::unix::fs::PermissionsExt;
                put(file, &signed);
                let closed = std::fs::Permissions::from_mode(0o0);
                std::fs::set_permissions(file, closed).unwrap();
                is(std::fs::read(file).is_ok(), "one that can't be read");
                std::fs::remove_file(file).unwrap();
                std::fs::create_dir(file).unwrap();
                is(true, "a directory of that name");
                std::fs::remove_dir(file).unwrap();
                put(file, stocks);
            }
            std::fs::write(&olean, b"stock Lean's").unwrap();
            found(Some(Found::Files(olean.clone())), "with its files");
            for file in [file, &olean] {
                std::fs::remove_file(file).unwrap();
            }
        }
        // The library's directory by a link with another name.
        #[cfg(unix)]
        {
            let link = build.join("link");
            std::os::unix::fs::symlink(&lib, &link).unwrap();
            assert!(find(&link, &module).is_some());
            put(&setup, stocks);
            assert_eq!(find(&link, &module), None);
            std::fs::remove_file(&setup).unwrap();
        }
        // Where the package keeps its setup files elsewhere, one that says where.
        let elsewhere = build.join("c \"d\"/P/M.setup.json");
        assert_eq!(setup_at(&olean, &setup), None);
        let (file, says) = setup_at(&olean, &elsewhere).unwrap();
        assert_eq!(file, setup);
        put(&file, &says);
        is(true, "none there");
        put(&elsewhere, &signed);
        is(true, "slean's Lake's there");
        put(&elsewhere, stocks);
        is(false, "stock Lake's there");
        let _ = std::fs::remove_dir_all(lib.ancestors().nth(5).unwrap());
    }
    // In a library directory that isn't called as Lake calls it, readers look beside the module.
    let lib = tmp_dir("taken-over-modules");
    let (olean, own) = (lib.join("P/M.olean"), lib.join("P/M.slean"));
    let elsewhere = lib.join("ir/P/M.setup.json");
    std::fs::create_dir_all(own.parent().unwrap()).unwrap();
    std::fs::write(&own, module_pack(module.clone(), 1)).unwrap();
    let (file, says) = setup_at(&olean, &elsewhere).unwrap();
    assert_eq!(file, lib.join("P/M.setup.json"));
    put(&file, &says);
    assert_eq!(find(&lib, &module), Some(Held::Own(own)));
    put(&elsewhere, stocks);
    assert_eq!(find(&lib, &module), None);
    let _ = std::fs::remove_dir_all(&lib);
}

/// spec 043 FR34: one thread gives a module that stays its new trace while another reads what's written down of it. (Dec 29: the first one held the file's lock and waited for what the
/// process knows of the pack, the other one held that and waited for the file's: neither went on.)
#[test]
fn a_module_that_stays_is_read_meanwhile() {
    use slean_pack::grown::{Asked, Kept};
    use std::sync::atomic::{AtomicBool, Ordering::SeqCst};
    static ENDED: AtomicBool = AtomicBool::new(false);
    let lib = library("read-meanwhile");
    let (own, trace) = (lib.join("P/M.slean"), lib.join("P/M.trace"));
    std::fs::create_dir_all(own.parent().unwrap()).unwrap();
    std::fs::write(&own, module_pack(name!("P.M"), 1)).unwrap();
    let asked = Asked {
        time: 1,
        given: [2; 32],
        record: Default::default(),
    };
    let kept = Kept {
        asked: Some(asked),
        ..Kept::default()
    };
    let says = "{\"depHash\": \"0\"}".to_string();
    lake_traces::fill_new(&own, &[(trace.clone(), says.clone())], &[], &kept).unwrap();
    let (tell, told) = std::sync::mpsc::channel();
    let its = trace.clone();
    std::thread::spawn(move || {
        for _ in 0..300 {
            let (was, _) = lake_traces::kept_in(&own, &its).unwrap();
            assert!(lake_traces::put_trace(&own, &its, &was, says.clone()).unwrap());
        }
        ENDED.store(true, SeqCst);
        tell.send(()).unwrap();
    });
    std::thread::spawn(move || {
        while !ENDED.load(SeqCst) {
            lake_traces::written_elsewhere(&trace);
            lake_traces::trace_of(&trace);
        }
    });
    let ended = told.recv_timeout(std::time::Duration::from_secs(60));
    ended.expect("each of the two waits for the other");
    let _ = std::fs::remove_dir_all(lib.ancestors().nth(4).unwrap());
}

/// spec 043 FR34, spec 017 FR81: what slean's Lake wrote down of a module is there as long as its pack is the module. Stock Lake that builds the module leaves
/// the pack there, beside its files; and one that takes the module from its cache does, too, beside its trace or its setup file; and a pack that another slean
/// made isn't read. (Dec 28: a module that official Lake had built since stayed as slean had built it, by the record in its old pack, and the ones above it
/// read official Lake's.)
#[test]
fn what_is_written_down_of_a_module_goes_with_it() {
    use slean_pack::grown::{Asked, Kept};
    let lib = library("written-down");
    let build = lib.ancestors().nth(2).unwrap();
    let (own, trace) = (lib.join("P/M.slean"), lib.join("P/M.trace"));
    let setup = build.join("ir/P/M.setup.json");
    for file in [&own, &setup] {
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
    }
    let raw = module_pack(name!("P.M"), 1);
    std::fs::write(&own, &raw).unwrap();
    let asked = Asked {
        time: 1,
        given: [2; 32],
        record: Default::default(),
    };
    let mut kept = Kept {
        finds: 3,
        asked: Some(asked),
        ..Kept::default()
    };
    let says = "{\"depHash\": \"0\"}".to_string();
    lake_traces::fill_new(&own, &[(trace.clone(), says.clone())], &[], &kept).unwrap();
    let is = || lake_traces::kept_in(&own, &trace);
    let found = || is().map(|(there, kept)| (there.trace, kept));
    let stayed = || {
        lake_traces::written_elsewhere(&trace);
        lake_traces::trace_of(&trace).map(|(_, stayed)| stayed)
    };
    assert_eq!(found(), Some((says.clone().into_bytes(), kept.clone())));
    assert_eq!(stayed(), Some(None));
    // from then on it's one that stayed as it was
    let (was, _) = is().unwrap();
    let to_stay =
        |was: &lake_traces::Written| lake_traces::put_trace(&own, &trace, was, says.clone());
    assert!(to_stay(&was).unwrap());
    kept.stayed = true;
    let there = Some((says.clone().into_bytes(), kept));
    assert_eq!((found(), stayed()), (there.clone(), Some(Some(3))));
    // (not by what it was before: another build may have made it since, and have left the same trace)
    assert!(!to_stay(&was).unwrap());
    // (nor does it get a trace for other imports then, which says that it's right with them)
    let (now, _) = is().unwrap();
    let stays = || to_stay(&now);
    assert!(stays().unwrap());
    for (file, stocks) in [
        (lib.join("P/M.olean"), "stock Lean's"),
        (trace.clone(), "{}"),
        (setup, "{}"),
    ] {
        std::fs::write(&file, stocks).unwrap();
        assert_eq!((found(), stayed()), (None, None), "{}", file.display());
        assert!(!stays().unwrap(), "{}", file.display());
        std::fs::remove_file(&file).unwrap();
        assert_eq!(found(), there);
    }
    let its = std::fs::read(&own).unwrap();
    std::fs::write(&own, as_another(&its)).unwrap();
    assert_eq!(found(), None);
    let _ = std::fs::remove_dir_all(build.ancestors().nth(2).unwrap());
}

/// spec 017 FR81: a setup file that can't be read says that stock Lake was there, and so does one of which nobody can say whether it's there, whoever asks. One that isn't there says nothing.
#[cfg(unix)]
#[test]
fn a_setup_file_that_nobody_can_look_at_is_stock_lake_s() {
    use std::os::unix::fs::PermissionsExt as _;
    let build = tmp_dir("closed");
    let module: Name = name!("P.M").into();
    let (lib, setup) = (build.join("lib/lean"), build.join("ir/P/M.setup.json"));
    let own = lib.join("P/M.slean");
    for f in [&own, &setup] {
        std::fs::create_dir_all(f.parent().unwrap()).unwrap();
    }
    std::fs::write(&own, module_pack(module.clone(), 1)).unwrap();
    let olean = lib.join("P/M.olean");
    let both = || {
        let says = [
            held::own_by(&olean, &held::Now),
            held::own_by(&olean, &held::Observed),
        ];
        assert_eq!(says[0], says[1]);
        says[0].clone()
    };
    let is_it = held::Own::Pack(own.clone());
    assert_eq!(both(), is_it);
    let mode = |path: &std::path::Path, mode| {
        std::fs::set_permissions(path, std::fs::Permissions::from_mode(mode)).unwrap();
    };
    let dir = setup.parent().unwrap();
    mode(dir, 0o000);
    // (root may look into any)
    if std::fs::metadata(&setup).is_err_and(|e| e.kind() == std::io::ErrorKind::NotFound) {
        mode(dir, 0o755);
        let _ = std::fs::remove_dir_all(&build);
        return;
    }
    assert_eq!(both(), held::Own::Nothing, "nobody can say");
    mode(dir, 0o755);
    assert_eq!(both(), is_it);
    std::fs::write(&setup, "{}").unwrap();
    mode(&setup, 0o000);
    assert_eq!(both(), held::Own::Nothing, "it's there, and says nothing");
    std::fs::remove_file(&setup).unwrap();
    assert_eq!(both(), is_it);
    let _ = std::fs::remove_dir_all(&build);
}

/// spec 031 FR106, spec 017 FR81: a `lake build` that looks for a module says which of stock Lake's files it asked about, those
/// that aren't there too. (The record of an earlier build held after stock Lake had failed on the module: `lake build` said it
/// was done, and `lean` that the module had no object file.)
#[test]
fn what_says_that_stock_lake_was_there_is_observed() {
    use slean_base::observe::{self, Event};
    use std::sync::Mutex;
    static SEEN: Mutex<Vec<(&str, PathBuf)>> = Mutex::new(Vec::new());
    fn see(e: &Event<'_>) {
        let (what, path) = match e {
            Event::Stat { path, .. } => ("asked", path),
            Event::Read { path, .. } => ("read", path),
            _ => return,
        };
        let path = PathBuf::from(String::from_utf8_lossy(path).into_owned());
        SEEN.lock().unwrap().push((what, path));
    }
    let build = tmp_dir("observed");
    let module: Name = name!("P.M").into();
    let (lib, setup) = (build.join("lib/lean"), build.join("ir/P/M.setup.json"));
    let (own, trace) = (lib.join("P/M.slean"), lib.join("P/M.trace"));
    for f in [&own, &setup] {
        std::fs::create_dir_all(f.parent().unwrap()).unwrap();
    }
    std::fs::write(&own, module_pack(module.clone(), 1)).unwrap();
    let seen = |file: &PathBuf| {
        let mut seen = std::mem::take(&mut *SEEN.lock().unwrap());
        seen.retain(|(_, p)| p == file);
        seen.into_iter().map(|(what, _)| what).collect::<Vec<_>>()
    };
    observe::set_hook(see);
    observe::set_on(true);
    assert!(held::find(&lib, &module).is_some());
    assert_eq!(seen(&setup), ["asked"], "none there");
    assert!(held::find(&lib, &module).is_some());
    assert_eq!(seen(&trace), ["asked"], "none there");
    std::fs::write(&trace, "{}").unwrap();
    assert!(held::find(&lib, &module).is_none());
    observe::set_on(false);
    assert_eq!(seen(&trace), ["asked", "asked", "read"]);
    let _ = std::fs::remove_dir_all(&build);
}

/// spec 017 FR54: a module's row in a package's pack is looked for in that very pack, whatever another one had there: a package installed anew has its modules in another order.
#[test]
fn a_module_s_row_is_of_the_very_pack() {
    use slean_pack::held::{row_at, row_of};
    let [a, b, c] = [name!("Pkg.A"), name!("Pkg.B"), name!("Pkg.C")].map(Name::from);
    let own = [(&a, 1), (&b, 2)].map(|(m, n)| Pack::of_bytes(module_pack(m.clone(), n)).unwrap());
    let [one, other] = [[0, 1], [1, 0]].map(|order| {
        let raw = merge::package(&order.map(|i: usize| &own[i])).unwrap();
        Pack::of_bytes(raw).unwrap()
    });
    assert_eq!([&a, &b].map(|m| row_of(&one, m)), [Some(0), Some(1)]);
    assert_eq!([&a, &b].map(|m| row_of(&other, m)), [Some(1), Some(0)]);
    for at in [None, Some(0), Some(1), Some(9)] {
        assert_eq!(
            [&a, &b, &c].map(|m| row_at(&other, m, at)),
            [Some(1), Some(0), None],
            "{at:?}"
        );
    }
}
