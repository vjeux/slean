//! slean_lean::env::pack_read: a package pack's modules as its search-path directory's (spec 017
//! FR54): listed by `findAllWithExt`, found under their `.olean` paths, named by `lean --deps`.

use lean_obj::LString;
use lean_types::List;
use lean_types::init::prelude::{Name, NameApi as _};
use lean_types::init::system::file_path::{FilePath, FilePathApi as _};
use lean_types::lean::compacted_region::CompactedRegionApi;
use lean_types::lean::declaration::ConstantInfoApi;
use lean_types::lean::environment::ModuleDataApi;
use lean_types::names::printed as name;
use lean_types::prelude::*;
use slean_lean::env::fs_view::Import;
use slean_lean::env::native_slean::deps_file;
use slean_lean::env::pack_read::{Parts, find_module, open_pack, package_modules, read};
use slean_pack::adapter::held_part_pack;
use slean_pack::held::{Found, Held, module_in};
use std::path::{Path, PathBuf};

pub(crate) fn fp(p: &Path) -> FilePath {
    FilePath::mk(LString::new(&p.to_string_lossy()))
}

/// The pack that the module `m` of the directory `dir` is in for an import.
fn held_in(dir: &Path, m: &str) -> Option<Held> {
    match module_in(&Import, dir, &module(m)).expect("packs that are read")? {
        Found::Held(held) => Some(held),
        Found::Files(_) | Found::Other(_) => None,
    }
}

/// All data parts of the module `m` of the directory `dir`, or why they can't be read.
pub(crate) fn read_or_not(dir: &Path, m: &str) -> Result<Parts, String> {
    let held = match module_in(&Import, dir, &module(m)) {
        Ok(Some(Found::Held(held))) => held,
        Ok(_) => return Err("no pack has it".into()),
        Err(e) => return Err(format!("{e:?}")),
    };
    read(&held, false, usize::MAX).map_err(|_| "an error of the import's".into())
}

/// The first `n` parts of the module `m` of the directory `dir`, or with `ir` of its IR, as an import reads them.
pub(crate) fn read_in(dir: &Path, m: &str, ir: bool, n: usize) -> Parts {
    let held = held_in(dir, m).expect("a pack has it");
    read(&held, ir, n).expect("its parts")
}

/// A package pack of two of stock Lean's core modules (`LEAN_SYSROOT`'s), written as `dir`'s
/// `core.slean`; `None` without a stock Lean.
fn core_pack(dir: &Path) -> Option<PathBuf> {
    core_pack_of(
        dir,
        &[("Init.Prelude", "Init/Prelude"), ("Init.Coe", "Init/Coe")],
    )
}

/// [`core_pack`] of `Init.Prelude` and one of Lean's smaller modules, another for each test that
/// builds `Init.Prelude`'s entries: packs of one content share what a process built of them, where
/// one test's entries built whole leave another's no deferred entry to look up.
fn prelude_pack(dir: &Path, with: (&str, &str)) -> Option<PathBuf> {
    core_pack_of(dir, &[("Init.Prelude", "Init/Prelude"), with])
}

/// The array of the IR declarations of a module's `.ir` part, by its extension's name: any other extension's entries wait here, too, as nobody has registered one.
fn functions_of(ir: &Parts) -> lean_obj::LArray<lean_obj::Obj> {
    use lean_types::lean::environment::ModuleDataApi as _;
    let ext = name("Lean.IR.declMapExt");
    let last = ir.iter().last().expect("stock Lean's IR parts");
    let of_it = last.fst().entries().iter().find(|e| *e.fst() == ext);
    let functions = of_it.expect("its functions").snd().clone();
    assert!(slean_lean::env::pack_read::is_deferred_marker(&functions));
    functions
}

/// The module whose name is printed so.
pub(crate) fn module(printed: &str) -> slean_base::names::Name {
    slean_base::names::printed(printed).collect()
}

/// [`core_pack`] of the core modules `modules` (name, path).
pub(crate) fn core_pack_of(dir: &Path, modules: &[(&str, &str)]) -> Option<PathBuf> {
    let lib = slean_test_env::stock_lean()?.join("lib/lean");
    let mut packs = Vec::new();
    for &(m, rel) in modules {
        let olean = lib.join(format!("{rel}.olean"));
        let img = slean_olean::image::Image::open_module(&olean).unwrap();
        let sig = olean.with_extension("ir.sig");
        let ir = sig.is_file().then(|| {
            slean_olean::image::Image::open_chain(&[sig.clone(), olean.with_extension("ir")])
                .expect("its IR parts")
        });
        let p =
            slean_pack::adapter::module_pack(&module(m), &img, ir.as_ref(), Vec::new()).unwrap();
        packs.push(slean_pack::raw::Pack::of_bytes(p).unwrap());
    }
    let refs: Vec<&slean_pack::raw::Pack> = packs.iter().collect();
    let raw = slean_pack::merge::package(&refs).ok()?;
    let path = dir.join(slean_pack::install::CORE);
    std::fs::write(&path, raw).ok()?;
    Some(path)
}

/// Module `m`'s own pack (`rel.slean` in `dir`), from stock Lean's core files (`LEAN_SYSROOT`'s):
/// an edited module of the package pack [`core_pack`] writes; `None` without a stock Lean.
pub(crate) fn own_pack(dir: &Path, m: &str, rel: &str) -> Option<PathBuf> {
    let lib = slean_test_env::stock_lean()?.join("lib/lean");
    let olean = lib.join(format!("{rel}.olean"));
    let img = slean_olean::image::Image::open_module(&olean).unwrap();
    let bytes = slean_pack::adapter::module_pack(&module(m), &img, None, Vec::new()).unwrap();
    let path = dir.join(format!("{rel}.slean"));
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    let tmp = path.with_extension("tmp");
    std::fs::write(&tmp, bytes).unwrap();
    std::fs::rename(&tmp, &path).unwrap();
    Some(path)
}

/// spec 017 DEC-12: a module's own pack beside the package pack of its directory overrides it (an
/// installed package's module edited in place): no package pack holds the module any more, for
/// `lean` and for Lake, and `lean --deps` names its own pack; the package's other modules stay the
/// package's.
#[test]
fn an_own_pack_overrides_the_package_pack() {
    crate::env_fs_view::in_session(|| {
        let dir = std::env::temp_dir().join(format!("slean-pack-dec12-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let Some(core) = core_pack(&dir) else {
            return;
        };
        let coe = dir.join("Init/Coe.olean");
        slean_lean::env::fs_view::begin_import_in(vec![dir.clone()]);
        let package_s = |row| Some(Held::Package(core.clone(), row));
        assert_eq!(held_in(&dir, "Init.Coe"), package_s(1));
        let own = own_pack(&dir, "Init.Coe", "Init/Coe").expect("Init.Coe's own pack");
        // (the next import sees the pack written since)
        slean_lean::env::fs_view::begin_import_in(vec![dir.clone()]);
        let its_own = Some(Held::Own(own.clone()));
        assert_eq!(held_in(&dir, "Init.Coe"), its_own);
        assert_eq!(
            deps_file(&name("Init.Coe"), &fp(&coe)).to_string().as_str(),
            own.to_string_lossy()
        );
        assert_eq!(held_in(&dir, "Init.Prelude"), package_s(0));
        use slean_pack::held::find;
        assert_eq!(find(&dir, &module("Init.Coe")), its_own);
        assert_eq!(find(&dir, &module("Init.Prelude")), package_s(0));
        let _ = std::fs::remove_dir_all(&dir);
    });
}

/// spec 044 FR22: what a module was read from is told by the pack read, not by what is at its path since: two
/// imports of one module, its pack replaced between them, are each of their own pack.
#[test]
fn a_module_is_known_by_the_pack_it_was_read_from() {
    use lean_obj::Value as _;
    use slean_lean::env::pack_read::{packs_read, read_parts};
    let dir = std::env::temp_dir().join(format!("slean-pack-read-from-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let is = |path: &Path| slean_pack::install::open(path).unwrap().key();
    // (one path, two modules' packs: another module's is as good as another version's)
    let own = dir.join("Own.slean");
    let mut read = Vec::new();
    for (m, rel) in [("Init.Coe", "Init/Coe"), ("Init.Dynamic", "Init/Dynamic")] {
        let pack = own_pack(&dir, m, rel).expect("the module's own pack");
        std::fs::rename(pack, &own).unwrap();
        crate::env_fs_view::in_session(|| {
            slean_lean::env::fs_view::begin_import_in(vec![dir.clone()]);
            let parts = read_parts(&own, false, 1).unwrap_or_else(|_| panic!("{m}'s parts"));
            read.push((parts, is(&own)));
        });
    }
    let data: Vec<_> = read
        .iter()
        .map(|(p, _)| p.get(0).unwrap().fst().as_obj())
        .collect();
    let ids: Vec<_> = read.iter().map(|(_, id)| Some(*id)).collect();
    assert_eq!(packs_read(&data), ids);
    assert_ne!(ids[0], ids[1]);
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 017 FR46: the code of a module that `leanir` writes is packs that hold what Lean's files do, byte for byte, and
/// reads back: both parts from the `.ir`, the first from the `.ir.sig`, which has no second. Each part is known by the
/// pack it was read from (spec 044 FR22), and a program that reads the file is given Lean's.
#[test]
fn a_modules_code_reads_back_from_its_packs() {
    use lean_obj::{LArray, Value as _};
    use lean_types::Prod;
    use slean_lean::env::module_data::{read_module_data_parts, write_module_code};
    use slean_lean::env::pack_read::{packs_read, read_code};
    let Some(stock) = slean_test_env::stock_lean() else {
        return;
    };
    let dir = std::env::temp_dir().join(format!("slean-pack-code-{}", std::process::id()));
    std::fs::create_dir_all(dir.join("Init")).unwrap();
    let file = |dir: &Path, part: &str| dir.join("Init").join(format!("Coe.{part}"));
    let files = |dir: &Path| ["ir.sig", "ir"].map(|part| fp(&file(dir, part))).to_vec();
    let lib = stock.join("lib/lean");
    let read = |dir: &Path| {
        let parts = read_module_data_parts(&LArray::from_vec(files(dir)));
        parts.unwrap_or_else(|_| panic!("{}'s files", dir.display()))
    };
    let of_lean = read(&lib);
    let to_write = files(&dir).into_iter().zip(of_lean.iter());
    let to_write = to_write.map(|(f, part)| Prod::new(f, part.fst().clone()));
    let to_write = LArray::from_vec(to_write.collect());
    assert!(write_module_code(&name("Init.Coe"), &to_write, true).is_ok());
    for part in ["ir.sig", "ir"] {
        assert!(slean_pack::adapter::holds_code(&file(&dir, part)));
        let bytes = slean_pack::adapter::held_part_file(&file(&dir, part));
        assert!(bytes == std::fs::read(file(&lib, part)).ok(), "{part}");
    }
    assert_eq!(read(&dir).len(), 2, "a program's read");
    crate::env_fs_view::in_session(|| {
        slean_lean::env::fs_view::begin_import_in(vec![dir.clone()]);
        assert!(read_code(&file(&lib, "ir"), 2).is_none(), "Lean's file");
        assert!(read_code(&file(&dir, "ir.sig"), 2).is_some_and(|r| r.is_err()));
        for (part, count) in [("ir.sig", 1), ("ir", 2)] {
            let path = file(&dir, part);
            let parts = read_code(&path, count).expect("a pack");
            let parts = parts.unwrap_or_else(|_| panic!("{part}'s {count} parts"));
            let data: Vec<_> = parts.iter().map(|p| p.fst().as_obj()).collect();
            let key = slean_pack::install::open(&path).unwrap().key();
            assert_eq!(packs_read(&data), vec![Some(key); count]);
        }
    });
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 017 FR45: a module's own pack serves the part files the module has, each at its stock path
/// (`pathExists`, `IO.FS.metadata`, `IO.FS.realPath`), as its package's pack does, and only those:
/// TorchLean keeps its proofs of rounding errors when the `.olean` of a module of its own is there,
/// and kept none of 3,303 (Dec 21). A module whose `.olean` is on disk, and one a `.slean` holding
/// nothing hides (its last build failed), are served by none.
#[test]
fn an_own_pack_serves_the_parts_its_module_has() {
    crate::env_fs_view::in_session(|| {
        let dir = std::env::temp_dir().join(format!("slean-pack-serves-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let Some(core) = core_pack(&dir) else {
            return;
        };
        let coe = |suffix: &str| dir.join(format!("Init/Coe{suffix}"));
        // (as the packs are at each question, whatever an import saw before)
        slean_lean::env::fs_view::begin_import_in(vec![dir.clone()]);
        let pack_of = |path: PathBuf| slean_pack::adapter::held_part_pack(&path);
        let served = |suffix: &str| pack_of(coe(suffix));
        assert_eq!(served(".ir"), Some(core.clone()), "the package's pack");
        // (`own_pack` writes no IR parts, which the package's version of the module has)
        let own = own_pack(&dir, "Init.Coe", "Init/Coe").expect("Init.Coe's own pack");
        for suffix in [".olean", ".olean.server", ".olean.private"] {
            assert_eq!(served(suffix), Some(own.clone()), "Init/Coe{suffix}");
        }
        for suffix in [".ir.sig", ".ir", ".ilean", ".trace", ".slean", ""] {
            assert_eq!(served(suffix), None, "Init/Coe{suffix}");
        }
        assert_eq!(pack_of(dir.join("core.olean")), None, "no module");
        assert_eq!(pack_of(dir.join("Init/Data.olean")), None);
        std::fs::write(coe(".olean"), b"a build under SLEAN_PACK=0").unwrap();
        assert_eq!(served(".olean.server"), None, "the module is its .olean");
        std::fs::remove_file(coe(".olean")).unwrap();
        std::fs::write(&own, b"").unwrap();
        assert_eq!(served(".olean"), None, "the module has no outputs");
        std::fs::remove_file(&own).unwrap();
        assert_eq!(served(".olean"), Some(core), "the package's again");
        let _ = std::fs::remove_dir_all(&dir);
    });
}

/// spec 017 FR45: a module whose name has a component with a `.` (`«D.e»`) is read from its package's pack as itself,
/// also where that holds the module whose name is the same but for the quotes (`D.e`). The directory that its `.olean`
/// path begins with was worked out from the length of its name, which has a `«` and a `»` that the path hasn't, so an
/// import said that there was no such module.
#[test]
fn a_module_named_with_a_dot_is_read_from_its_package_s_pack() {
    use lean_types::lean::environment::{ModuleData, ModuleDataApi as _};
    crate::env_fs_view::in_session(|| {
        let dir = std::env::temp_dir().join(format!("slean-pack-dotted-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        // (each made of another module of Lean's, whose constants tell the two apart)
        let made_of = [("«D.e»", "Init/Coe"), ("D.e", "Init/Dynamic")];
        let core = core_pack_of(&dir, &made_of).expect("a package's pack");
        slean_lean::env::fs_view::begin_import_in(vec![dir.clone()]);
        let constants = |data: &ModuleData| -> Vec<u64> {
            let names = data.const_names().iter();
            names.map(|n| n.hash()).collect()
        };
        let lib = slean_test_env::stock_toolchain().unwrap().join("lib/lean");
        let quoted = Name::str(Name::anonymous(), LString::new("D.e"));
        for (m, file, (_, of)) in [
            (quoted, "D.e.olean", made_of[0]),
            (name("D.e"), "D/e.olean", made_of[1]),
        ] {
            let search_path = List::from_vec(vec![fp(&dir)]);
            let found = find_module(&search_path, &m).unwrap_or_else(|_| panic!("{file}"));
            let (olean, Some(Found::Held(held))) = found else {
                panic!("{file}: no such module")
            };
            assert_eq!(olean, dir.join(file));
            let parts = read(&held, false, 1).unwrap_or_else(|_| panic!("{file}: its parts"));
            let of = fp(&lib.join(format!("{of}.olean")));
            let of = slean_lean::env::module_data::read_module_data(&of).expect("Lean's own");
            let read = constants(parts.get(0).unwrap().fst());
            assert_eq!(read, constants(of.fst()), "{file}");
            assert_eq!(held_part_pack(&olean), Some(core.clone()), "{file}");
        }
        let _ = std::fs::remove_dir_all(&dir);
    });
}

/// spec 017 FR54: a directory's package pack holds its modules for every reader that asks for
/// them by their `.olean` paths: they are listed as that directory's modules (the pack itself is
/// none), found as the pack's (a module it lacks is not), and `lean --deps` names the pack, the
/// file a `make` rule built from the list can see (spec 017 FR44). One whose build failed is not listed
/// (spec 017 DEC-12).
#[test]
fn a_package_pack_s_modules_are_its_directory_s() {
    let dir = std::env::temp_dir().join(format!("slean-pack-read-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let Some(core) = core_pack(&dir) else {
        return;
    };
    let mut listed = package_modules(&dir).unwrap_or_default();
    listed.sort();
    assert_eq!(listed, ["Init/Coe", "Init/Prelude"]);
    let prelude = dir.join("Init/Prelude.olean");
    let there = Held::Package(core.clone(), 0);
    assert_eq!(held_in(&dir, "Init.Prelude"), Some(there));
    assert_eq!(held_in(&dir, "Init.Data"), None);
    // spec 017 FR45: each part file the module has is served from the pack (`pathExists`,
    // `IO.FS.metadata`), and only those.
    let lib = slean_test_env::stock_toolchain().unwrap().join("lib/lean");
    for suffix in [
        ".olean",
        ".olean.server",
        ".olean.private",
        ".ir.sig",
        ".ir",
    ] {
        let has = lib.join(format!("Init/Prelude{suffix}")).is_file();
        let served = held_part_pack(&dir.join(format!("Init/Prelude{suffix}")));
        assert_eq!(served, has.then(|| core.clone()), "Init/Prelude{suffix}");
    }
    assert_eq!(held_part_pack(&dir.join("Init/Data.olean")), None);
    let named = deps_file(&name("Init.Prelude"), &fp(&prelude));
    assert_eq!(named.to_string().as_str(), core.to_string_lossy());
    // `findAllWithExt sp "olean"`: the pack's modules at their `.olean` paths, the pack none.
    let sp = List::from_vec(vec![fp(&dir)]);
    let listed = || -> Vec<String> {
        let found =
            slean_lean::data::util::path::find_all_with_ext(&sp, LString::new("olean")).unwrap();
        let mut found: Vec<String> = found
            .iter()
            .map(|f| f.to_string().as_str().to_owned())
            .collect();
        found.sort();
        found
    };
    let at = |m: &str| dir.join(m).to_string_lossy().into_owned();
    assert_eq!(listed(), [at("Init/Coe.olean"), at("Init/Prelude.olean")]);
    // A module whose outputs Lake removed before a build that failed.
    std::fs::create_dir_all(dir.join("Init")).unwrap();
    slean_pack::held::hide(&dir, &module("Init.Prelude")).unwrap();
    assert!(dir.join("Init/Prelude.slean").is_file());
    assert_eq!(listed(), [at("Init/Coe.olean")]);
    std::fs::remove_dir_all(&dir).unwrap();
}

/// spec 017 FR54: once a by-itself import has read every part, the packs it opened on its thread
/// are let go of, their memos and mappings (`import Lean` from the core's package pack kept 860 MB
/// of memo tables to the end of the process, Dec 18), whatever the import's path: the header's
/// kept import as `importModules`'.
#[test]
fn a_by_itself_import_lets_go_of_its_packs() {
    let dir = std::env::temp_dir().join(format!("slean-pack-release-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    if core_pack(&dir).is_none() {
        return;
    }
    let parts = read_in(&dir, "Init.Prelude", false, 3);
    assert!(parts.len() > 0);
    assert_eq!(slean_lean::env::pack_read::open_packs(), 1);
    slean_lean::elab::import::release_packs();
    assert_eq!(slean_lean::env::pack_read::open_packs(), 0);
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 017 FR54: a thread opens a package pack once and finds it again by its path while the file
/// is the one it opened (a header's import asks for its package's pack once per part of each module
/// it holds: reading the pack's header each time opened the CDN pack 202,000 times for one file
/// importing Mathlib), through a link of it in another directory too (a CDN install links its one
/// pack into each package's), and opens a file replaced at the path again.
#[test]
fn a_package_pack_is_opened_once_per_file() {
    use slean_lean::env::pack_read::PackMat;
    let dir = std::env::temp_dir().join(format!("slean-pack-open-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("other")).unwrap();
    let Some(core) = core_pack(&dir) else {
        return;
    };
    slean_lean::env::pack_read::release_open();
    let a = PackMat::open(&core).unwrap();
    assert!(std::rc::Rc::ptr_eq(&a, &PackMat::open(&core).unwrap()));
    let link = dir.join("other").join(slean_pack::install::CORE);
    std::fs::hard_link(&core, &link).unwrap();
    assert!(std::rc::Rc::ptr_eq(&a, &PackMat::open(&link).unwrap()));
    assert_eq!(slean_lean::env::pack_read::open_packs(), 1);
    // Replaced at the path (another pack renamed over it, as packs are written): opened again.
    let fresh = dir.join("fresh");
    std::fs::create_dir_all(&fresh).unwrap();
    let other = core_pack_of(&fresh, &[("Init.Prelude", "Init/Prelude")]).unwrap();
    std::fs::rename(&other, &core).unwrap();
    let b = PackMat::open(&core).unwrap();
    assert!(!std::rc::Rc::ptr_eq(&a, &b), "the new file's pack");
    assert_eq!(slean_lean::env::pack_read::open_packs(), 2);
    slean_lean::env::pack_read::release_open();
    assert_eq!(slean_lean::env::pack_read::open_packs(), 0);
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 017 FR54, FR58: the parts a process built from a package pack are found again
/// through any link of it: Lake's `--setup` names each package's link of a CDN install's one pack,
/// where the import's walk found the module through the first search-path directory holding it
/// (kept by path, every part `lake build` read was built again: 18 s of a 24 s file importing
/// Mathlib).
#[test]
fn a_package_pack_s_parts_are_found_through_any_link() {
    use lean_obj::Value as _;
    let dir = std::env::temp_dir().join(format!("slean-pack-links-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("other")).unwrap();
    let Some(core) = core_pack(&dir) else {
        return;
    };
    std::fs::hard_link(&core, dir.join("other").join(slean_pack::install::CORE)).unwrap();
    let read = |d: &Path| read_in(d, "Init.Prelude", false, 3);
    let first = read(&dir);
    let again = read(&dir.join("other"));
    assert!(first.len() > 0);
    let data = |parts: &Parts| parts.get(0).unwrap().fst().as_obj().clone();
    assert!(
        data(&first).ptr_eq(&data(&again)),
        "the parts built through the first link"
    );
    slean_lean::env::pack_read::release_open();
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 017 FR65: a `lean` of its own (no Lake `--setup`) reads a module from its own pack only up
/// to the part its import reads too: the exported part alone, then the whole chain for an
/// `import all`, the exported part built once.
#[test]
fn a_module_s_own_pack_is_read_only_up_to_the_part_read() {
    use lean_obj::Value as _;
    crate::env_fs_view::in_session(|| {
        let dir = std::env::temp_dir().join(format!("slean-pack-own-parts-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        if own_pack(&dir, "Init.Coe", "Init/Coe").is_none() {
            return;
        }
        let read = |n: usize| read_in(&dir, "Init.Coe", false, n);
        let exported = read(1);
        assert_eq!(exported.len(), 1, "the exported part alone");
        let all = read(usize::MAX);
        assert_eq!(
            all.len(),
            3,
            "Init.Coe's exported, server and private parts"
        );
        assert!(
            exported
                .get(0)
                .unwrap()
                .as_obj()
                .ptr_eq(all.get(0).unwrap().as_obj()),
            "the exported part built once"
        );
        let _ = std::fs::remove_dir_all(&dir);
    });
}

/// spec 017 FR74: a module's own pack whose official files' heads aren't in their order, all its checksums being right, is an error that names the file and says why, for
/// whoever reads its data or its code. (It was a module without parts: `leanchecker` said no more than that it couldn't read the module.)
#[test]
fn a_module_s_own_pack_with_its_parts_out_of_order_is_an_error() {
    use slean_pack::form::changed::Apart;
    use slean_pack::form::layout::{Table, part};
    crate::env_fs_view::in_session(|| {
        let dir = std::env::temp_dir().join(format!("slean-parts-order-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let Some(path) = own_pack(&dir, "Init.Coe", "Init/Coe") else {
            return;
        };
        let mut apart = Apart::of(&std::fs::read(&path).unwrap()).expect("a file of ours");
        let exchanged = |columns: &mut [Vec<_>]| columns[1].swap(0, 2);
        apart
            .change_columns(Table::Part, part::COLUMNS, exchanged)
            .expect("its heads");
        std::fs::write(&path, apart.file()).unwrap();
        for ir in [false, true] {
            let read = read(&Held::Own(path.clone()), ir, usize::MAX);
            let error = read.err().expect("an error");
            let why = slean_init::system::init::system::io_error::to_string(error);
            let why = why.as_str();
            let says = why.contains("Coe.slean") && why.contains("out of place");
            assert!(says, "code: {ir}: {why}");
        }
        let _ = std::fs::remove_dir_all(&dir);
    });
}

/// spec 017 FR82: an import that has the first part of a module from a pack, and comes to it again as `all`, gets the other parts
/// from that very pack: with the file there another by then, it's an error that names it. (The other version's private part
/// would refer to an exported one that the import doesn't have.)
#[test]
fn a_raised_module_s_parts_are_of_the_pack_of_the_first() {
    use lean_obj::Value as _;
    let dir = std::env::temp_dir().join(format!("slean-pack-raised-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let Some(path) = own_pack(&dir, "Init.Coe", "Init/Coe") else {
        return;
    };
    let whole = |parts: &_| slean_lean::env::pack_read::whole(&name("Init.Coe"), parts, usize::MAX);
    let first = read_in(&dir, "Init.Coe", false, 1);
    let all = whole(&first).expect("its pack").expect("from a pack");
    assert_eq!((first.len(), all.len()), (1, 3));
    let [a, b] = [&first, &all].map(|p| p.get(0).unwrap().as_obj().clone());
    assert!(a.ptr_eq(&b), "the part that it had");

    // As a build replaces it, though by one that holds the same.
    let new = dir.join("new");
    std::fs::copy(&path, &new).unwrap();
    std::fs::rename(&new, &path).unwrap();
    let said = whole(&first).err().expect("another file");
    let said = slean_init::system::init::system::io_error::to_string(said);
    let said = said.as_str();
    assert!(
        said.contains("was replaced while it was being imported"),
        "{said}"
    );
    assert!(said.contains(path.to_str().unwrap()), "{said}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 017 FR82: a pack can have two names, and what a process built of it is kept by the file. An import that finds it by one of
/// them has it with that name, whatever has become of the other one since; and gets the parts that it lacks from there.
#[test]
fn a_pack_of_two_names_is_the_one_that_the_import_found() {
    use lean_obj::Value as _;
    let dir = std::env::temp_dir().join(format!("slean-pack-names-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let [one, other] = ["one", "other"].map(|d| dir.join(d));
    std::fs::create_dir_all(other.join("Init")).unwrap();
    std::fs::create_dir_all(&one).unwrap();
    let Some(path) = own_pack(&one, "Init.Coe", "Init/Coe") else {
        return;
    };
    let link = other.join("Init/Coe.slean");
    std::fs::hard_link(&path, &link).unwrap();
    let says = |parts: &Parts| -> Vec<String> {
        let paths = parts.iter().map(|p| p.snd().file_path().to_string());
        paths.map(|p| p.as_str().to_owned()).collect()
    };
    let by = |path: &Path, n: usize| vec![path.to_str().unwrap().to_owned(); n];
    let first = read_in(&one, "Init.Coe", false, 1);
    assert_eq!(says(&first), by(&path, 1));

    // The first name is another file's now.
    let new = dir.join("new");
    std::fs::copy(&path, &new).unwrap();
    std::fs::rename(&new, &path).unwrap();
    let again = read_in(&other, "Init.Coe", false, 1);
    assert_eq!(says(&again), by(&link, 1));
    let [a, b] = [&first, &again].map(|p| p.get(0).unwrap().fst().as_obj().clone());
    assert!(a.ptr_eq(&b), "built once");
    let whole = slean_lean::env::pack_read::whole(&name("Init.Coe"), &again, usize::MAX);
    let whole = whole.expect("the file is there").expect("from a pack");
    assert_eq!(says(&whole), by(&link, 3));
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 017 FR65: an import builds a module's data chain only up to the part it reads: the
/// exported part alone is one part built, and a later read of the whole chain (an `import all`)
/// builds the server's and private parts, keeping the exported part it built first.
#[test]
fn a_module_s_private_part_is_built_only_when_read() {
    use lean_obj::Value as _;
    let dir = std::env::temp_dir().join(format!("slean-pack-parts-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    if core_pack(&dir).is_none() {
        return;
    }
    let read = |n: usize| read_in(&dir, "Init.Coe", false, n);
    let exported = read(1);
    assert_eq!(exported.len(), 1, "the exported part alone");
    let all = read(3);
    assert_eq!(
        all.len(),
        3,
        "Init.Coe's exported, server and private parts"
    );
    assert!(
        exported
            .get(0)
            .unwrap()
            .as_obj()
            .ptr_eq(all.get(0).unwrap().as_obj()),
        "the exported part built once"
    );
    slean_lean::env::pack_read::release_open();
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 017 FR58, FR65: the build ahead of a module kept only in part (an import at the exported
/// level built its exported part alone) extends the chain to the parts a later import at the private
/// level reads, from the part kept: it built nothing, the chain counted as built, and the later
/// import built the private parts one module after another on its own thread.
#[test]
fn the_build_ahead_extends_a_chain_kept_in_part() {
    use lean_obj::Value as _;
    use slean_lean::env::pack_read::{Job, build_ahead, release_open};
    let dir = std::env::temp_dir().join(format!("slean-pack-ahead-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    // A pack no other test makes: a module's parts are kept for the process by the pack's content,
    // and a test reading the same core pack concurrently had kept Init.Coe's whole chain, which the
    // build ahead then found built (1 run of 3).
    let Some(path) = core_pack_of(
        &dir,
        &[
            ("Init.Prelude", "Init/Prelude"),
            ("Init.Coe", "Init/Coe"),
            ("Init.Notation", "Init/Notation"),
        ],
    ) else {
        return;
    };
    let exported = read_in(&dir, "Init.Coe", false, 1);
    assert_eq!(exported.len(), 1, "the exported part alone");
    let row = held_in(&dir, "Init.Coe").expect("a pack has it").row();
    let job = Job {
        pack: open_pack(&path).expect("the pack"),
        path: path.as_path().into(),
        row,
        parts: [usize::MAX, 0],
    };
    let built = build_ahead(&job).expect("the build ahead");
    assert_eq!(built, 2, "the server and private parts built ahead");
    assert_eq!(
        build_ahead(&job).expect("again"),
        0,
        "kept that far: nothing built again"
    );
    let all = read_in(&dir, "Init.Coe", false, 3);
    assert_eq!(
        all.len(),
        3,
        "Init.Coe's exported, server and private parts"
    );
    assert!(
        exported
            .get(0)
            .unwrap()
            .as_obj()
            .ptr_eq(all.get(0).unwrap().as_obj()),
        "extended from the exported part, not built again"
    );
    release_open();
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 017 FR58: a module's own pack is the caller's alone, and gone once the module is built, as no other module
/// reads it: kept until the import's end, the tables of Mathlib's 8,731 took 2 GB.
#[test]
fn the_build_ahead_lets_go_of_a_module_s_own_pack() {
    use slean_lean::env::pack_read::{Job, PackMat, build_ahead, open_packs, release_open};
    let dir = std::env::temp_dir().join(format!("slean-pack-ahead-own-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let Some(own) = own_pack(&dir, "Init.Coe", "Init/Coe") else {
        return;
    };
    release_open();
    let job = Job {
        pack: open_pack(&own).expect("the pack"),
        path: own.as_path().into(),
        row: 0,
        parts: [usize::MAX, 0],
    };
    let built = build_ahead(&job).expect("the build ahead");
    assert_eq!(built, 3, "its three data parts");
    assert_eq!(open_packs(), 0);
    let alone = PackMat::open(&own).expect("the pack opens");
    assert_eq!((std::rc::Rc::strong_count(&alone), open_packs()), (1, 0));
    let _ = std::fs::remove_dir_all(&dir);
}

/// Whether the process may write at `p`.
#[cfg(target_os = "linux")]
fn can_be_written(p: usize) -> bool {
    let maps = std::fs::read_to_string("/proc/self/maps").unwrap();
    let of = |line: &str| {
        let mut words = line.split(' ');
        let (from, to) = words.next()?.split_once('-')?;
        let [from, to] = [from, to].map(|at| usize::from_str_radix(at, 16).unwrap());
        let access = words.next()?;
        (from <= p && p < to).then(|| access.starts_with("rw"))
    };
    maps.lines().find_map(of).expect("mapped memory")
}

/// spec 003 FR33: of two imports side by side one gets a module that a thread of the other one has built, which has many more to build. Nobody can write there by then. (Dec 29, 2026: it could be
/// written, and the kernel took `False` from there.)
#[test]
#[cfg(target_os = "linux")]
fn what_another_import_s_thread_built_is_read_only_when_it_s_read() {
    use lean_obj::Value as _;
    use slean_lean::env::pack_read::{Job, build_ahead};
    use std::sync::atomic::{AtomicBool, Ordering::SeqCst};
    let dir = std::env::temp_dir().join(format!("slean-pack-beside-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let Some(own) = own_pack(&dir, "Init.Coe", "Init/Coe") else {
        return;
    };
    let (is_built, is_read) = (AtomicBool::new(false), AtomicBool::new(false));
    std::thread::scope(|s| {
        s.spawn(|| {
            let _making = slean_rt::making::making();
            let job = Job {
                pack: open_pack(&own).expect("the pack"),
                path: own.as_path().into(),
                row: 0,
                parts: [usize::MAX, 0],
            };
            assert_eq!(build_ahead(&job).expect("the build ahead"), 3);
            is_built.store(true, SeqCst);
            // (its next module, and so on)
            let next = slean_rt::making::Of::file(1);
            while !is_read.load(SeqCst) {
                slean_rt::alloc::persistent(next, || ());
            }
        });
        while !is_built.load(SeqCst) {
            std::thread::yield_now();
        }
        // (all three: of fewer the reader gets a new array of its own)
        let parts = read_in(&dir, "Init.Coe", false, usize::MAX);
        let mut its = vec![parts.as_obj().addr()];
        for part in parts.iter() {
            let data = part.fst();
            its.extend([
                part.as_obj().addr(),
                data.as_obj().addr(),
                data.imports().as_obj().addr(),
            ]);
        }
        let written: Vec<bool> = its.into_iter().map(can_be_written).collect();
        is_read.store(true, SeqCst);
        assert_eq!(written, [false; 10]);
    });
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 003 FR33, spec 010 FR64: what somebody asks for by itself is read-only when he has it, and the next one lies behind it, whichever thread asks. (Red before: each lay on a page of its own, which
/// was closed behind it.)
#[test]
#[cfg(target_os = "linux")]
fn what_is_asked_for_by_itself_takes_no_page() {
    let dir = std::env::temp_dir().join(format!("slean-pack-alone-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let Some(_) = prelude_pack(&dir, ("Init.SizeOf", "Init/SizeOf")) else {
        return;
    };
    let entries = functions_of(&read_in(&dir, "Init.Prelude", true, 2));
    let names = read_in(&dir, "Init.Prelude", false, 1);
    let names = names.get(0).expect("its data").fst().const_names().clone();
    let names = slean_lean::env::pack_read::built(lean_obj::retype(names));
    let names = lean_obj::Shared::new(names);
    let entries = lean_obj::Shared::new(entries);
    let asked = |t: usize| {
        let (names, entries) = (names.clone(), entries.clone());
        move || {
            let of = |n: &lean_obj::Obj| {
                let n = Name::from_obj(n.clone());
                let its = slean_lean::env::pack_read::deferred_entry(entries.get(), &n);
                Some(its.expect("they wait")?.addr())
            };
            let mine = names.get().iter().skip(t).step_by(4);
            mine.filter_map(of).collect::<Vec<usize>>()
        }
    };
    let threads: Vec<_> = (0..4).map(|t| std::thread::spawn(asked(t))).collect();
    let all: Vec<usize> = threads
        .into_iter()
        .flat_map(|t| t.join().unwrap())
        .collect();
    let pages: std::collections::BTreeSet<usize> = all.iter().map(|at| at / 4096).collect();
    assert!(all.len() > 400, "{} functions", all.len());
    assert!(pages.iter().all(|page| !can_be_written(page * 4096)));
    assert!(
        4 * pages.len() < all.len(),
        "{} on {} pages",
        all.len(),
        pages.len()
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 017 FR65: the build ahead (FR58) builds the parts its import reads: the exported part for
/// a `module`'s import, the server's too in the server, and every part at the private level (a
/// file that is not a `module` imports everything, its imports' proofs included); and nothing of a module's data where only its code
/// is taken.
#[test]
fn the_build_ahead_builds_the_parts_its_import_reads() {
    use lean_types::lean::environment::OLeanLevel::{Exported, Private, Server};
    use slean_lean::env::import_needs::{Asks, How, Takes};
    let of = |level, all, exported, meta| {
        let asks = Asks {
            level,
            signatures: false,
        };
        let how = How {
            all,
            exported,
            meta,
        };
        // (of what a module imports that is itself imported with neither `all` nor `meta`)
        let above = Takes {
            all: false,
            ..Takes::at_first(false)
        };
        above.below(how, asks).map(|takes| takes.parts(asks))
    };
    const ALL: usize = usize::MAX;
    assert_eq!(of(Exported, false, true, false), Some([1, 0]));
    assert_eq!(of(Exported, false, true, true), Some([1, ALL]));
    assert_eq!(of(Exported, false, false, true), None);
    assert_eq!(of(Server, false, true, false), Some([2, ALL]));
    assert_eq!(of(Server, false, false, false), Some([0, ALL]));
    assert_eq!(of(Private, false, true, false), Some([ALL, ALL]));
}

/// spec 017 FR59: a pack-held module's IR declarations (`declMapExt`'s entries of its `.ir` part,
/// which `findEnvDecl` reads a module at a time) are not built at import: the part holds a deferred
/// marker in their place, from which `getModuleIREntries` builds them when first read.
#[test]
fn a_pack_held_module_s_ir_declarations_are_built_when_read() {
    let dir = std::env::temp_dir().join(format!("slean-pack-ir-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    if prelude_pack(&dir, ("Init.SizeOf", "Init/SizeOf")).is_none() {
        return;
    }
    let functions = functions_of(&read_in(&dir, "Init.Prelude", true, 2));
    // (whoever asks for its elements has it built)
    assert!(!functions.is_empty() && functions.filled());
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 017 FR59: a module's deferred entries are read from its pack as the import opened it. Lake
/// writes a built module's records into its pack in place, after another module of the same `lake
/// build` may have imported it: the directory then names a section past the end of that import's
/// mapping. Read again from there it was refused, and the entries counted as none (Dec 21: `lake
/// build` failed in every new package).
#[test]
fn a_module_s_deferred_entries_are_read_after_lake_wrote_its_records() {
    use lean_types::lean::environment::ModuleDataApi as _;
    use slean_lean::env::pack_read as pr;
    let dir = std::env::temp_dir().join(format!("slean-pack-records-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let Some(own) = own_pack(&dir, "Init.Coe", "Init/Coe") else {
        return;
    };
    let parts = read_in(&dir, "Init.Coe", false, usize::MAX);
    let markers: Vec<_> = parts
        .iter()
        .flat_map(|p| {
            p.fst()
                .entries()
                .iter()
                .map(|e| e.snd().clone())
                .collect::<Vec<_>>()
        })
        .filter(pr::is_deferred_marker)
        .collect();
    assert!(!markers.is_empty(), "the module has deferred entries");
    let record = slean_pack::lake_traces::Record {
        data: vec![b' '; 1 << 16],
        mtime: (0, 0),
    };
    let records = [("Coe.trace".to_string(), record)].into_iter().collect();
    slean_pack::lake_traces::fill_pack(&own, &records).expect("Lake's records written");
    for m in &markers {
        pr::build(m).expect("read from the pack as it was opened");
        assert!(!m.is_empty());
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 015 FR73: every part of a pack-held module an import reads (its data, public and private,
/// its IR, the marker of its IR declarations) names the pack it was read from, so imports reading
/// different parts of it know the same build: one number for a pack, by whichever link of its file it is
/// opened, another for another file, whatever that says of itself, none for an object read from no pack.
#[test]
fn every_part_of_a_module_names_the_pack_it_was_read_from() {
    use lean_obj::Value as _;
    use lean_types::lean::environment::ModuleDataApi as _;
    use slean_lean::env::pack_read::{is_deferred_marker, pack_numbers};
    let pack_number = |o: &lean_obj::Obj| pack_numbers(&[o])[0];
    let dir = std::env::temp_dir().join(format!("slean-pack-number-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let two = [("Init.Prelude", "Init/Prelude"), ("Init.Coe", "Init/Coe")];
    let one = [("Init.Prelude", "Init/Prelude")];
    let numbers = |sub: &str, modules: &[(&str, &str)]| {
        let dir = dir.join(sub);
        if !dir.exists() {
            std::fs::create_dir_all(&dir).unwrap();
            core_pack_of(&dir, modules)?;
        }
        let read = |ir| read_in(&dir, "Init.Prelude", ir, 3);
        let mut numbers = std::collections::BTreeSet::new();
        for part in read(false).iter().chain(read(true).iter()) {
            numbers.insert(pack_number(part.fst().as_obj()).expect("a pack's data"));
            for e in part.fst().entries().iter() {
                if is_deferred_marker(e.snd()) {
                    numbers.insert(pack_number(e.snd().as_obj()).expect("a pack's marker"));
                }
            }
        }
        Some(Vec::from_iter(numbers))
    };
    let Some(a) = numbers("a", &two) else {
        return;
    };
    assert_eq!(a.len(), 1, "one pack: {a:?}");
    let link = |sub: &str| {
        let to = dir.join(sub);
        std::fs::create_dir_all(&to).unwrap();
        (dir.join("a/core.slean"), to.join("core.slean"))
    };
    let (from, to) = link("link");
    std::fs::hard_link(from, to).unwrap();
    assert_eq!(numbers("link", &two), Some(a.clone()));
    let (from, to) = link("copy");
    std::fs::copy(from, to).unwrap();
    let copy = numbers("copy", &two).expect("the copy");
    assert_eq!(copy.len(), 1, "one pack: {copy:?}");
    assert_ne!(copy, a, "another file");
    let b = numbers("b", &one).expect("another pack");
    assert_eq!(b.len(), 1, "one pack: {b:?}");
    assert_ne!(a, b, "another content");
    assert_eq!(
        pack_number(lean_obj::LArray::<lean_obj::Obj>::new().as_obj()),
        None
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 015 FR64: the code the interpreter decodes from a pack-held module's pack, no `Decl` object
/// built, is the code of the declaration built from it: every IR declaration of `Init.Prelude`
/// decodes from its row of the pack (`pack_decl_code`: its name checked there, an imported
/// declaration's code) with the same signature and body as from the object the module's deferred
/// entries build, and a row asked for another name gives none.
#[test]
fn a_pack_held_module_s_ir_declarations_decode_from_the_pack_as_built() {
    use slean_ir::decode::{Decoder, LiveObj, View as _};
    use slean_ir::packobj::{PackObj, PackSrc};
    use slean_ir::types::{Callable as _, Decl, Terminal};
    use slean_pack::format::Ref;
    let dir = std::env::temp_dir().join(format!("slean-pack-ir-decode-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    if prelude_pack(&dir, ("Init.Tactics", "Init/Tactics")).is_none() {
        return;
    }
    let ir = read_in(&dir, "Init.Prelude", true, 2);
    let marker = functions_of(&ir);
    let src = PackSrc::open(&dir.join(slean_pack::install::CORE)).expect("the pack");
    let (tt, values) = src.views().unwrap();
    let at = |r| PackObj::new(&src, tt, values, r);
    let module = src
        .module_row(&slean_ir::name::Name::from_dotted("Init.Prelude"))
        .unwrap();
    let part = src.ir_part(module.expect("the module")).expect("its IR");
    let decl_map_ext = slean_ir::name::Name::from_dotted("Lean.IR.declMapExt");
    let decls = at(Ref::Value(part.entries))
        .array()
        .unwrap()
        .into_iter()
        .find(|p| Decoder::new().name(p.field(0).unwrap()).unwrap() == decl_map_ext)
        .expect("declMapExt's entries")
        .field(1)
        .unwrap()
        .array()
        .unwrap();
    assert!(decls.len() > 1000, "Init.Prelude's declarations");
    // Each declaration built alone (`deferred_entry`), unless another test built the entries whole:
    // building them whole here would end their deferral for the tests after this one.
    let whole = slean_lean::env::pack_read::find_deferred(&marker, &name("Nat.add"))
        .is_none()
        .then(|| slean_lean::env::pack_read::built(marker.clone()));
    for (i, row) in decls.iter().enumerate() {
        let f = Decoder::new().name(row.field(0).unwrap()).unwrap();
        let d = match &whole {
            Some(all) => all.get(i).expect("as many declarations").clone(),
            None => {
                slean_lean::env::pack_read::deferred_entry(&marker, &lean_types::names::object(&f))
                    .expect("a deferred marker")
                    .expect("the declaration")
            }
        };
        let live = LiveObj(lean_obj::ffi::as_raw(&d) as slean_ir::abi::Obj);
        let Ref::Value(r) = row.r else {
            panic!("{f}: a declaration that is not a value row");
        };
        let code = slean_ir::packobj::pack_decl_code(
            &src,
            r,
            f.clone(),
            slean_ir::code::Meaning::Of(None),
            true,
        )
        .unwrap();
        assert!(code.is_some_and(|c| c.is_imported()), "{f}: its row's code");
        let from_pack = Decoder::new().decl(*row, Some(f.clone())).unwrap();
        let from_object = Decoder::new().decl(live, Some(f.clone())).unwrap();
        assert!(
            from_pack == from_object,
            "{f}: decoded from the pack as built"
        );
        // (without its body: what a caller goes by, and of an extern all)
        let alone = Decoder::new().without_body(live, Some(f.clone())).unwrap();
        let callers = |d: &Decl| {
            let (params, ty) = (d.params().to_vec(), d.result_type().clone());
            (d.name().clone(), params, ty, d.ext().map(<[_]>::to_vec))
        };
        assert!(callers(&alone) == callers(&from_object), "{f}");
        let is_right = match &alone {
            Decl::Fdecl { body, .. } => {
                body.instrs.is_empty() && matches!(body.term, Terminal::Unreachable)
            }
            Decl::Extern { .. } => alone == from_object,
        };
        assert!(is_right, "{f}: its body");
    }
    let (first, other) = (&decls[0], &decls[1]);
    let Ref::Value(r) = first.r else { panic!() };
    let other_name = Decoder::new().name(other.field(0).unwrap()).unwrap();
    let code = slean_ir::packobj::pack_decl_code(
        &src,
        r,
        other_name,
        slean_ir::code::Meaning::Of(None),
        true,
    )
    .unwrap();
    assert!(code.is_none(), "a row holds its own declaration only");
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 017 FR59: the interpreter's lookup of one IR declaration of a pack-held module builds it
/// alone, by a binary search over the module's deferred entries (`Nat.add`, an `extern` of
/// `Init.Prelude`), and finds no declaration of a name the module lacks; a reader decoding it from
/// the pack finds the pack the import read and the declaration's row; the module's entries, built
/// whole later, still hold it.
#[test]
fn a_pack_held_module_s_ir_declaration_is_built_alone_when_looked_up() {
    let dir = std::env::temp_dir().join(format!("slean-pack-ir-one-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let Some(pack) = prelude_pack(&dir, ("Init.Core", "Init/Core")) else {
        return;
    };
    let ir = read_in(&dir, "Init.Prelude", true, 2);
    let marker = functions_of(&ir);
    let field0 = |d: &lean_obj::Obj| Name::from_obj(d.ctor().expect("a Decl").field(0).clone());
    let find = |n: &str| {
        slean_lean::env::pack_read::find_deferred(&marker, &name(n)).expect("a deferred marker")
    };
    let (at, id, row) = find("Nat.add").expect("Init.Prelude declares Nat.add");
    assert_eq!(&*at, pack.as_path(), "the pack the import read");
    let is = slean_pack::install::open(&pack).unwrap().key();
    assert!(id == is, "that pack");
    assert_eq!(
        find("Nat.add").map(|(_, _, r)| r),
        Some(row),
        "the same row again"
    );
    assert!(find("Nat.noSuchDeclaration").is_none());
    let look = |n: &Name| slean_lean::env::pack_read::deferred_entry(&marker, n);
    let add = look(&name("Nat.add"))
        .expect("a deferred marker")
        .expect("Init.Prelude declares Nat.add");
    assert!(field0(&add) == name("Nat.add"), "the declaration looked up");
    assert!(
        look(&name("Nat.noSuchDeclaration"))
            .expect("a deferred marker")
            .is_none()
    );
    // spec 017 FR72: whoever held the array before finds the entries in it once they are built, threads
    // that build them at once all of them.
    let before = marker.clone();
    let waiting = slean_lean::env::pack_read::entries_len(&marker);
    assert!(!before.filled() && waiting > 1000);
    let shared = lean_obj::Shared::new(marker);
    std::thread::scope(|s| {
        for _ in 0..8 {
            let marker = shared.clone();
            s.spawn(move || {
                let all = slean_lean::env::pack_read::built(marker.into_inner());
                assert_eq!(all.len(), waiting);
            });
        }
    });
    assert_eq!(before.len(), waiting);
    assert!(before.iter().any(|d| field0(d) == name("Nat.add")));
    assert!(!slean_lean::env::pack_read::is_deferred_marker(&before));
    assert_eq!(slean_lean::env::pack_read::entries_len(&before), waiting);
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 017 FR72: whoever reads a field where an environment has the states of its extensions, a constant those that its elaboration left,
/// or a module its entries, has what waits there built, and it's the value that says so. Any other value is another structure's of that
/// shape, and has nothing built, whether the object can be looked at or may have lost some of its parts. (Up to v4.35.0 `RecursorInfo` has
/// an `Environment`'s shape: with the first tactic of its own that split a hypothesis, each file built all 30,963 arrays of entries that
/// `import Lean` defers, 3 s of processor time. And from Dec 26 on every read of a field of an object that may have lost a part did so: a
/// loop over a structure of three values and a flag.) An array where states should be is asked at the extensions' indices, which only a
/// process with extensions has: slean-cli's `a_program_s_own_structures_have_no_entries_made`.
#[test]
fn what_waits_is_built_by_the_value_that_is_read() {
    use lean_obj::{LArray, LTask, Obj, Value as _};
    use lean_types::lean::environment::ModuleDataApi as _;
    use slean_lean::env::pack_read::{built, entries_wait_in, is_deferred_marker};
    use slean_lean::env::raw_fields::{ALWAYS, before_read};
    let dir = std::env::temp_dir().join(format!("slean-pack-ir-shape-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    if prelude_pack(&dir, ("Init.ShareCommon", "Init/ShareCommon")).is_none() {
        return;
    }
    let ir = read_in(&dir, "Init.Prelude", true, 2);
    let its = ir.iter().last().expect("stock Lean's IR parts").fst();
    let entries = its.entries();
    let deferred = || {
        let of = entries.iter().filter(|e| is_deferred_marker(e.snd()));
        of.map(|e| e.snd().as_obj().clone()).collect::<Vec<_>>()
    };
    let waits = &functions_of(&ir).into_obj();
    let all = deferred().len();

    let number = Obj::boxed;
    let array = |of: &[Obj]| LArray::from_slice(of).into_obj();
    let pair = |a, b| Obj::new_ctor_from(0, [a, b], &[]);
    let some = |x| Obj::new_ctor_from(1, [x], &[]);
    let state = |imported: &[Obj]| pair(array(imported), number(0));
    let name = || Name::str(Name::anonymous(), LString::new("a")).into_obj();
    let text = || LString::new("a text").into_obj();
    let room = || LArray::<Obj>::with_capacity(4).into_obj();
    // Nine states, the one with the index 5 having what waits, behind a module without entries and one with some.
    let mut states = vec![state(&[array(&[])]); 9];
    states[5] = state(&[array(&[]), array(&[number(7)]), waits.clone()]);
    let states = array(&states);
    assert!(entries_wait_in(&states, || vec![2, 5]));
    assert!(entries_wait_in(&states, || vec![5, 40]));
    assert!(!entries_wait_in(&states, || vec![2, 4, 6, 40]));
    // (its parts by themselves, and other values with arrays in the places where a state has them)
    let nine = |x: Obj| array(&vec![x; 9]);
    for other in [
        number(0),
        number(7),
        name(),
        state(&[waits.clone()]),
        waits.clone(),
        nine(number(7)),
        nine(array(&[waits.clone()])),
        nine(pair(number(7), array(&[waits.clone()]))),
        nine(pair(waits.clone(), number(7))),
        nine(state(&[number(7), waits.clone()])),
        nine(state(&[array(&[]), room(), array(&[number(7)])])),
        nine(Obj::new_ctor_from(0, [array(&[waits.clone()])], &[])),
    ] {
        assert!(!entries_wait_in(&other, || vec![2, 5]), "{other:?}");
        assert!(
            is_deferred_marker(LArray::cast_ref(waits)),
            "nobody reads it for that"
        );
    }

    // Each field that's told of in every process: another structure's value has nothing built, whether somebody may look at the object or
    // not.
    let task = |x| some(LTask::pure(x).into_obj());
    let others = [
        number(0),
        number(7),
        name(),
        text(),
        some(number(7)),
        some(array(&[number(7)])),
        task(number(7)),
        pair(number(7), array(&[number(7)])),
    ];
    // (`entries` is the last of them, and arrays are asked by what's in them)
    let last = ALWAYS.len() as u32 - 1;
    let arrays = [
        nine(number(7)),
        nine(array(&[number(7)])),
        nine(pair(number(7), array(&[number(7)]))),
        nine(pair(name(), array(&[number(7)]))),
        nine(pair(number(7), waits.clone())),
        nine(state(&[array(&[]), room()])),
    ];
    let of_all = (0..=last).flat_map(|n| others.iter().map(move |x| (n, x)));
    for (n, value) in of_all.chain(arrays.iter().map(|x| (last, x))) {
        let whole = pair(value.clone(), number(0));
        for o in [None, Some(&whole)] {
            before_read(n, o, value);
            assert_eq!(deferred().len(), all, "field {n}: {value:?}");
        }
    }
    before_read(last, None, entries.as_obj());
    assert_eq!(deferred().len(), 0);
    assert!(built(LArray::from_obj(waits.clone())).len() > 1000);
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 017 FR72: a thread that has looked through an array of all modules' entries for Lean's code keeps it, and doesn't look through it again. An array that it can't keep unchanged, since nobody else
/// has it, is looked through each time: with other entries in it, which wait, these are built. So are those of an array that lies where another one lay.
#[test]
fn an_array_that_can_change_is_looked_through_again() {
    use lean_obj::{LArray, Obj, Value as _};
    use lean_types::lean::environment::ModuleDataApi as _;
    use slean_lean::env::pack_read::{build_in_state, is_deferred_marker};
    let dir = std::env::temp_dir().join(format!("slean-pack-looked-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    if prelude_pack(&dir, ("Init.Tactics", "Init/Tactics")).is_none() {
        return;
    }
    let ir = ["Init.Prelude", "Init.Tactics"].map(|m| read_in(&dir, m, true, 2));
    let parts = ir.iter().flat_map(|parts| parts.iter());
    let arrays = parts.flat_map(|p| p.fst().entries().iter().cloned().collect::<Vec<_>>());
    let waiting = arrays.map(|e| e.snd().clone()).filter(is_deferred_marker);
    let waiting: Vec<LArray<Obj>> = waiting.collect();
    let [first, second, third, ..] = &waiting[..] else {
        panic!("{} arrays that wait", waiting.len())
    };
    let state =
        |of: &LArray<LArray<Obj>>| Obj::new_ctor_from(0, [of.as_obj().clone(), Obj::boxed(0)], &[]);

    // nobody else has it: it's changed in its place
    let mine = LArray::from_vec(vec![LArray::<Obj>::new()]);
    let at = mine.as_obj().addr();
    let whole = Obj::new_ctor_from(0, [mine.into_obj(), Obj::boxed(0)], &[]);
    build_in_state(&whole, true);
    let mut mine = LArray::<LArray<Obj>>::from_obj(whole.ctor().expect("a state").field(0).clone());
    drop(whole);
    mine.make_mut().set(0, first.clone());
    assert_eq!(mine.as_obj().addr(), at);
    let whole = Obj::new_ctor_from(0, [mine.into_obj(), Obj::boxed(0)], &[]);
    assert!(is_deferred_marker(first));
    build_in_state(&whole, true);
    assert!(!is_deferred_marker(first));

    // somebody else has it: the thread has it from the first look on, and who changes it gets a copy
    let mut ours = LArray::from_vec(vec![LArray::<Obj>::new()]);
    let whole = state(&ours);
    assert_eq!(ours.as_obj().rc(), 2);
    for _ in 0..2 {
        build_in_state(&whole, true);
        assert_eq!(ours.as_obj().rc(), 3);
    }
    drop(whole);
    let at = ours.as_obj().addr();
    ours.make_mut().set(0, second.clone());
    assert_ne!(ours.as_obj().addr(), at);
    build_in_state(&state(&ours), true);
    assert!(!is_deferred_marker(second));

    // what an extension has made of its entries, where it's these alone, goes the same way
    let theirs = LArray::from_vec(vec![third.clone()]).into_obj();
    let whole = Obj::new_ctor_from(0, [theirs.clone(), theirs], &[]);
    build_in_state(&whole, false);
    assert!(!is_deferred_marker(third));
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 017 FR72: the states that a constant's elaboration leaves are a task's, and nobody can look at them before that has ended: all that
/// waits is built then, where the object is such a constant, or may be one as nobody may look at it. A structure of its shape that has
/// another task there has nothing built. (In a process of its own: it's all that waits in the process.)
#[test]
fn what_waits_is_built_where_a_constant_s_states_are_not_there_yet() {
    use lean_obj::{LTask, Obj, Value as _};
    use lean_types::externs::init::system::promise;
    use lean_types::lean::environment::{ModuleDataApi as _, kinds::AsyncConst};
    use slean_lean::env::pack_read::is_deferred_marker;
    use slean_lean::env::raw_fields::{For, before_read, watched};
    let test = "env_pack_read::what_waits_is_built_where_a_constant_s_states_are_not_there_yet";
    if !crate::goes_on_alone(test) {
        return;
    }
    let number = Obj::boxed;
    let made = |fields: Vec<Obj>, bytes| Obj::new_ctor_from(0, fields, &vec![0; bytes]);
    let done = || LTask::pure(number(0)).into_obj();
    let name = || Name::str(Name::anonymous(), LString::new("a")).into_obj();
    let info = |signature| made(vec![name(), signature, done()], 1);
    slean_rt::task::keep_or_init_task_manager(1, true);
    let promise = promise::new::<Obj>();
    let running = Obj::new_ctor_from(1, [promise::result_q(&promise).into_obj()], &[]);
    let constant = |info| made(vec![info, running.clone(), done()], 1);
    // (the field `exts?`, and that it's the constant's as Lean has it)
    let (objects, bytes) = <AsyncConst as lean_obj::Kind>::STRUCTURE;
    assert_eq!((objects, bytes), (3, 1));
    let is_its = |(_, field, s, _): &(_, u32, slean_lean::env::raw_fields::Shape, _)| {
        (*field, s.objects, s.scalars) == (1, objects, bytes)
    };
    let (exts, ..) = watched(For::All).find(is_its).expect("it's told of");
    // (each time with entries that wait)
    let builds = |modules: (&str, &str), o: Option<&Obj>| {
        let dir = format!("slean-pack-exts-{}-{}", modules.0, std::process::id());
        let dir = std::env::temp_dir().join(dir);
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        prelude_pack(&dir, modules)?;
        let ir = read_in(&dir, modules.0, true, 2);
        let its = ir.iter().last().expect("stock Lean's IR parts").fst();
        let waits = || its.entries().iter().any(|e| is_deferred_marker(e.snd()));
        assert!(waits(), "{modules:?}");
        before_read(exts, o, &running);
        let built = !waits();
        let _ = std::fs::remove_dir_all(&dir);
        Some(built)
    };
    let other = constant(info(number(7)));
    let first = ("Init.Core", "Init/Core");
    let Some(built) = builds(first, Some(&other)) else {
        return;
    };
    assert!(!built, "another structure's");
    assert_eq!(builds(first, Some(&constant(info(done())))), Some(true));
    let second = ("Init.Coe", "Init/Coe");
    assert_eq!(builds(second, None), Some(true));
    promise::resolve(number(0), &promise);
}

/// spec 017 FR59: a lookup of a pack-held module's declaration by its name builds none of the pack's
/// names: the thread holds as much after looking each IR declaration of `Init.Prelude` up as before,
/// and once it let go of its packs. The names each module's initializers looked up, about 23,000,
/// were built and stayed in Lake's process for the whole `lake build`.
#[test]
fn a_lookup_in_a_pack_builds_no_name() {
    use slean_lean::env::pack_read::{built, find_deferred, release_open};
    let dir = std::env::temp_dir().join(format!("slean-pack-ir-names-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    // two packs of the same declarations: the names are read from the entries of one, built whole,
    // and looked up in the other
    let entries_of = |at: &str, with| {
        let at = dir.join(at);
        std::fs::create_dir_all(&at).unwrap();
        prelude_pack(&at, with)?;
        Some(functions_of(&read_in(&at, "Init.Prelude", true, 2)))
    };
    let (Some(one), Some(other)) = (
        entries_of("one", ("Init.Util", "Init/Util")),
        entries_of("other", ("Init.Notation", "Init/Notation")),
    ) else {
        return;
    };
    let decls = built(one);
    let names: Vec<Name> = decls
        .iter()
        .map(|d| Name::from_obj(d.ctor().expect("a Decl").field(0).clone()))
        .collect();
    assert!(names.len() > 1000, "Init.Prelude's declarations");
    // what this thread's heaps hold
    let held = || {
        let heaps = slean_rt::alloc::heap_stats().heaps;
        let me = heaps.iter().find(|h| h.mine).expect("this thread's").tid;
        let mine = heaps.iter().filter(|h| h.tid == me);
        mine.map(|h| h.usage.live).sum::<usize>()
    };
    let before = held();
    for n in &names {
        assert!(
            find_deferred(&other, n)
                .expect("a deferred marker")
                .is_some()
        );
    }
    let grown = held().saturating_sub(before);
    assert!(grown < 4096, "{grown} bytes for {} lookups", names.len());
    release_open();
    let kept = held().saturating_sub(before);
    assert!(
        kept < 4096,
        "{kept} bytes kept after the packs were let go of"
    );
    // another name that has a declaration's hash is another name
    for (n, last) in names.iter().step_by(20).flat_map(|n| [(n, ""), (n, "zz")]) {
        let fields = [
            lean_obj::Value::into_obj(Name::anonymous()),
            lean_obj::Value::into_obj(LString::new(last)),
        ];
        let hash = slean_rt::containers::name::hash_of(n.obj());
        let same_hash = lean_obj::Obj::new_ctor(1, fields, 8).u64(0, hash).finish();
        let found = find_deferred(&other, &lean_obj::Value::from_obj(same_hash));
        assert!(found.expect("a deferred marker").is_none());
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 017 FR74: a file that somebody has changed on purpose can say of a function that it's at another one's place, or behind the last one of its module. Whoever asks for one by its name isn't
/// given another one for it, but what Lean's search finds among the module's entries, and no process ends by it. (Here the second module's functions are said to begin one earlier than they do.)
#[test]
fn a_function_that_is_said_to_be_at_another_place_is_not_given() {
    use slean_lean::env::pack_read::{built, deferred_entry, find_deferred, named_entry};
    use slean_pack::form::{changed::Apart, layout::module};
    let dir = std::env::temp_dir().join(format!("slean-pack-ir-behind-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let [one, other] = ["one", "other"].map(|at| dir.join(at));
    std::fs::create_dir_all(&one).unwrap();
    std::fs::create_dir_all(&other).unwrap();
    let with = ("Init.Data.Option.Basic", "Init/Data/Option/Basic");
    let Some(path) = prelude_pack(&one, with) else {
        return;
    };
    let whole = std::fs::read(&path).unwrap();
    let pack = slean_pack::raw::Pack::of_bytes(whole.clone()).unwrap();
    let second = slean_pack::adapter::module_names(&pack).unwrap()[1].to_string();
    let mut changed = Apart::of(&whole).expect("a file");
    let from = changed.word_of_module(1, module::FUNCTIONS).unwrap();
    let number = u32::from_le_bytes(from.try_into().unwrap());
    from.copy_from_slice(&(number - 1).to_le_bytes());
    std::fs::write(other.join(slean_pack::install::CORE), changed.file()).unwrap();
    let [functions, marker] =
        [&one, &other].map(|dir| functions_of(&read_in(dir, &second, true, 2)));
    let name_of = |d: &lean_obj::Obj| Name::from_obj(d.ctor().expect("a Decl").field(0).clone());
    let names: Vec<Name> = built(functions).iter().map(name_of).collect();
    assert!(names.len() > 100, "{}", names.len());
    for n in &names {
        assert!(find_deferred(&marker, n).is_none(), "{n}: its row is told");
        assert!(deferred_entry(&marker, n).is_none(), "{n}: another one's");
    }
    for n in &names {
        let its = named_entry(marker.clone(), n).expect("the module has it");
        assert!(name_of(&its) == *n, "{n}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// Where `a` and `b` first differ as values (scalars, strings, and the constructors and arrays of
/// them), `None` when they are the same value. `same` keeps the pairs of objects already found to be
/// (a value's subterms are shared).
pub(crate) fn difference(
    a: &lean_obj::Obj,
    b: &lean_obj::Obj,
    same: &mut std::collections::HashSet<(usize, usize)>,
) -> Option<String> {
    use lean_obj::graph::{Node, node};
    use lean_obj::{LArray, Obj, Value as _};
    if a.unbox().is_some() || b.unbox().is_some() {
        return (a.unbox() != b.unbox()).then(|| format!("{a:?}, {b:?}"));
    }
    let pair = (a.addr(), b.addr());
    if same.contains(&pair) {
        return None;
    }
    let mut within = |what: &str, xs: &[Obj], ys: &[Obj]| {
        let mut each = xs.iter().zip(ys).enumerate();
        each.find_map(|(i, (x, y))| Some(format!("{what} {i}, {}", difference(x, y, same)?)))
    };
    let found = if a.is_array() && b.is_array() {
        let (a, b) = (LArray::<Obj>::cast_ref(a), LArray::<Obj>::cast_ref(b));
        let (a, b): (Vec<_>, Vec<_>) = (a.iter().cloned().collect(), b.iter().cloned().collect());
        let lengths = (a.len() != b.len()).then(|| format!("lengths {}, {}", a.len(), b.len()));
        lengths.or_else(|| within("element", &a, &b))
    } else if a.is_string() && b.is_string() {
        let (a, b) = (LString::cast_ref(a), LString::cast_ref(b));
        // (how many characters it has stands beside the bytes, for `String.length`)
        let whole = |s: &LString| (s.as_bytes().to_vec(), s.utf8_len());
        (whole(a) != whole(b)).then(|| format!("{:?}, {:?}", whole(a), whole(b)))
    } else if let (Some(x), Some(y)) = (a.ctor(), b.ctor()) {
        let shape = |c: &lean_obj::Ctor<'_>| {
            let scalars: Vec<u8> = (0..c.scalar_size()).map(|i| c.u8(i)).collect();
            (c.tag(), c.num_objs(), scalars)
        };
        let shapes = (shape(&x) != shape(&y)).then(|| format!("{:?}, {:?}", shape(&x), shape(&y)));
        shapes.or_else(|| within("field", x.fields(), y.fields()))
    } else if (a.tag(), b.tag()) == (Some(250), Some(250)) {
        // `LeanMPZ`: a big number. (`ShareCommon.shareCommon'` tells an imported one by the size that its header says: spec 010 FR40.)
        // SAFETY: a live object.
        let size =
            |o: &Obj| unsafe { slean_rt_core::object::lean_object_byte_size(o.addr() as *mut _) };
        // (whether it's a `Nat` or an `Int`, it doesn't say)
        let parts = |o| lean_obj::Int::cast_ref(o).parts();
        let whole = |o| (parts(o), size(o));
        (whole(a) != whole(b)).then(|| format!("{:?}, {:?}", whole(a), whole(b)))
    } else if let (Node::ScalarArray { .. }, Node::ScalarArray { .. }) = (node(a), node(b)) {
        let bytes = |o| match node(o) {
            Node::ScalarArray { elem, data } => (elem, data.to_vec()),
            _ => unreachable!("asked above"),
        };
        (bytes(a) != bytes(b)).then(|| format!("{:?}, {:?}", bytes(a), bytes(b)))
    } else {
        Some(format!("{a:?}, {b:?}"))
    };
    if found.is_none() {
        same.insert(pair);
    }
    found
}

/// Looks every entry of the deferred extensions of module `m` up by its name in the package pack of
/// the directory `alone`, and compares it with the one in the module's entries built whole from
/// `whole`'s, a pack of the same modules under another content id; the entries looked up of each
/// extension are added to `looked_up`.
fn look_each_up(
    whole: &Path,
    alone: &Path,
    m: &str,
    looked_up: &mut std::collections::BTreeMap<String, usize>,
) {
    use lean_types::lean::environment::ModuleDataApi as _;
    use slean_lean::env::pack_read as pr;
    let lcnf_decls = ["baseExt", "monoExt"].map(|e| name(&format!("Lean.Compiler.LCNF.{e}")));
    // (others' entries wait, too, and not all of them have a name: these are asked for one by its name)
    let others = [
        "Lean.Compiler.LCNF.impureSigExt",
        "Lean.declRangeExt",
        "Lean.docStringExt",
        "Lean.IR.declMapExt",
    ];
    let asked: Vec<Name> = lcnf_decls.iter().cloned().chain(others.map(name)).collect();
    for ir in [false, true] {
        let read = |dir: &Path| {
            let parts = read_in(dir, m, ir, usize::MAX);
            let entries = parts.iter().flat_map(|p| {
                let of_part = p.fst().entries().clone();
                let of_part: Vec<_> = of_part
                    .iter()
                    .map(|e| (e.fst().clone(), e.snd().clone()))
                    .collect();
                of_part
            });
            let deferred: Vec<_> = entries
                .filter(|(ext, es)| pr::is_deferred_marker(es) && asked.contains(ext))
                .collect();
            deferred
        };
        let (whole, alone) = (read(whole), read(alone));
        assert_eq!(whole.len(), alone.len());
        for ((ext, whole), (ext2, alone)) in whole.iter().zip(&alone) {
            assert!(ext == ext2);
            let mut same = std::collections::HashSet::new();
            let entries = pr::built(whole.clone());
            for e in entries.iter() {
                let mut at = e.ctor().expect("an entry").field(0);
                if lcnf_decls.contains(ext) {
                    at = at.ctor().expect("a Decl's signature").field(0);
                }
                let at = Name::from_obj(at.clone());
                // `None` once the module's entries were built whole: no lookup before this one did.
                let found =
                    pr::deferred_entry(alone, &at).expect("the module's entries are unbuilt");
                let found = found.expect("the module holds the entry");
                let differs = difference(&found, e, &mut same);
                assert_eq!(differs, None, "the entry the module's entries hold");
            }
            let none = pr::deferred_entry(alone, &name("no.such.declaration"));
            assert!(none.expect("the module's entries are unbuilt").is_none());
            let ext = slean_init::core_data::init::data::to_string::name::name_to_string(
                ext.clone(),
                true,
            );
            *looked_up.entry(ext.as_str().to_string()).or_insert(0) += entries.len();
        }
    }
}

/// spec 017 FR59: a lookup of one name among a pack-held module's deferred entries (an LCNF
/// declaration, whose name is its signature's; a signature; a declaration's ranges; a docstring; an
/// IR declaration) builds that entry alone, the one the module's entries hold, and leaves them
/// unbuilt; a name the module lacks finds none. The compiler built every declaration of a module to
/// look one up.
#[test]
fn a_pack_held_module_s_entry_is_built_alone_when_looked_up() {
    let root = std::env::temp_dir().join(format!("slean-pack-one-entry-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(&root).unwrap();
    let Some(pack) = core_pack(&root) else {
        return;
    };
    // The pack twice, each in a file of its own: a process shares what it built of a pack by the file (spec 017 FR74).
    let [whole, alone] = [1u8, 2].map(|n| {
        let dir = root.join(n.to_string());
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::copy(&pack, dir.join(slean_pack::install::CORE)).unwrap();
        dir
    });
    let mut looked_up = std::collections::BTreeMap::new();
    look_each_up(&whole, &alone, "Init.Prelude", &mut looked_up);
    assert_eq!(
        looked_up.len(),
        6,
        "every deferred extension: {looked_up:?}"
    );
    let _ = std::fs::remove_dir_all(&root);
}

/// The name that an entry is (`true`), or that it begins with: a name is told by its last part, a text or a number, since others have two fields and eight bytes, too (`SpecEntry`).
fn name_of(e: &lean_obj::Obj) -> Option<(Name, bool)> {
    let is_name = |o: &lean_obj::Obj| {
        let c = o.ctor().filter(|c| c.has_shape(2, 8));
        c.is_some_and(|c| match c.tag() {
            1 => c.field(1).is_string(),
            2 => c.field(1).unbox().is_some(),
            _ => false,
        })
    };
    let name = |o: &lean_obj::Obj| is_name(o).then(|| Name::from_obj(o.clone()));
    let first = |o: &lean_obj::Obj| o.ctor()?.fields().first().cloned();
    let below = || {
        let first_one = first(e)?;
        name(&first_one).or_else(|| name(&first(&first_one)?))
    };
    name(e)
        .map(|n| (n, true))
        .or_else(|| Some((below()?, false)))
}

/// spec 017 FR59: of every table whose entries wait and stand in the order of their names, one is asked for by its name: of the pack, and nothing else is built. An entry that begins with the name
/// (a pair, a structure) is built alone, the one that the table has (`named_entry`), and who asks again gets the same object; of a table of names (`TagAttribute`, `TagDeclarationExtension`) it's said
/// whether the name is there (`has_name`), with nothing built. A name that the module lacks isn't found, and neither is another name with the hash of one that's there. Once the entries are there, the
/// answers are the same.
#[test]
fn every_table_in_order_is_asked_by_a_name_and_not_built() {
    use lean_types::lean::environment::ModuleDataApi as _;
    use slean_lean::env::pack_read as pr;
    let root = std::env::temp_dir().join(format!("slean-pack-by-name-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(&root).unwrap();
    // (two packs of the same module: the names are read from the entries of one, built whole, and asked of the other)
    let entries_of = |at: &str, with| -> Option<Vec<(Name, lean_obj::LArray<lean_obj::Obj>)>> {
        let at = root.join(at);
        std::fs::create_dir_all(&at).unwrap();
        prelude_pack(&at, with)?;
        let parts = read_in(&at, "Init.Prelude", false, usize::MAX);
        let all: Vec<_> = parts.iter().map(|p| p.fst().entries().clone()).collect();
        let all = all.iter().flat_map(|its| its.iter());
        Some(all.map(|e| (e.fst().clone(), e.snd().clone())).collect())
    };
    let (Some(one), Some(other)) = (
        entries_of("one", ("Init.Util", "Init/Util")),
        entries_of("other", ("Init.Notation", "Init/Notation")),
    ) else {
        return;
    };
    let in_order = |names: &[(Name, bool)]| {
        let less = |two: &[(Name, bool)]| {
            slean_rt::containers::name::quick_cmp(&two[0].0, &two[1].0).is_lt()
        };
        names.windows(2).all(less)
    };
    let with_hash_of = |n: &Name| -> Name {
        let fields = [
            lean_obj::Value::into_obj(Name::anonymous()),
            lean_obj::Value::into_obj(LString::new("zz")),
        ];
        let hash = slean_rt::containers::name::hash_of(n.obj());
        lean_obj::Value::from_obj(lean_obj::Obj::new_ctor(1, fields, 8).u64(0, hash).finish())
    };
    let mut asked = std::collections::BTreeMap::new();
    for ((ext, whole), (ext2, waits)) in one.iter().zip(&other) {
        assert!(ext == ext2);
        if !pr::is_deferred_marker(waits) {
            continue;
        }
        let whole = pr::built(whole.clone());
        // (where Lean looks one up by its name, the module has sorted them)
        let names: Option<Vec<(Name, bool)>> = whole.iter().map(name_of).collect();
        let Some(names) = names.filter(|names| in_order(names)) else {
            continue;
        };
        let ext = lean_types::names::kept(ext).to_string();
        let mut same = std::collections::HashSet::new();
        let mut ask = |entries: &lean_obj::LArray<lean_obj::Obj>| {
            for ((n, is_it), entry) in names.iter().zip(whole.iter()) {
                if *is_it {
                    assert!(pr::has_name(entries, n), "{ext}");
                    assert!(!pr::has_name(entries, &with_hash_of(n)), "{ext}");
                    continue;
                }
                let its = pr::named_entry(entries.clone(), n).expect("an entry");
                assert_eq!(difference(&its, entry, &mut same), None, "{ext}");
                let none = pr::named_entry(entries.clone(), &with_hash_of(n));
                assert!(none.is_none(), "{ext}");
                let again = pr::named_entry(entries.clone(), n);
                assert!(again.is_some_and(|again| again.ptr_eq(&its)), "{ext}");
            }
            let missing = name("no.such.declaration");
            match names.first() {
                Some((_, true)) => assert!(!pr::has_name(entries, &missing), "{ext}"),
                _ => assert!(
                    pr::named_entry(entries.clone(), &missing).is_none(),
                    "{ext}"
                ),
            }
        };
        ask(waits);
        assert!(pr::is_deferred_marker(waits), "{ext}: it was built whole");
        // (an LCNF declaration is asked for by its signature's name in the pack alone: slean's own search of the array that's there has its own order)
        let of_a_parent = |e: &lean_obj::Obj| {
            e.ctor()
                .is_some_and(|c| c.field(0).ctor().is_some_and(|c| c.tag() == 0))
        };
        if !whole.iter().any(of_a_parent) {
            ask(&pr::built(waits.clone()));
        }
        let of_names = names.first().is_some_and(|(_, is_it)| *is_it);
        asked.insert(ext, (names.len(), of_names));
    }
    for (ext, of_names) in [
        ("Lean.protectedExt", true),
        ("Lean.declRangeExt", false),
        (
            "_private.Lean.Util.CollectAxioms.0.Lean.exportedAxiomsExt",
            false,
        ),
        ("_private.Lean.Structure.0.Lean.structureExt", false),
        ("reducibilityCore", false),
        ("Lean.Compiler.LCNF.specExtension", false),
        ("Lean.Compiler.LCNF.monoExt", false),
    ] {
        let its = asked.get(ext).map(|its| its.1);
        assert_eq!(its, Some(of_names), "{ext}: {asked:?}");
    }
    let _ = std::fs::remove_dir_all(&root);
}

/// spec 017 FR59: names of one hash side by side in a table whose entries wait (`Name.hash` takes every number from 2^64 on for 17): who asks for one of them gets its entry and never another one's, whichever
/// was asked for before, once and again; and of one that isn't there it's said so, also where its number is the one of another form (spec 014 FR78). How many entries a name has (`count_named`, spec 015 FR92) is the
/// same before and after they're built. The names are in the order of `Name.quickCmp`, by hand: by their hashes, then by their last parts.
#[test]
fn names_of_one_hash_are_told_apart_in_what_waits() {
    use lean_obj::{LArray, Nat, Obj, Value as _};
    use lean_types::Prod;
    use lean_types::lean::environment::ModuleDataApi as _;
    use slean_base::names::Part;
    use slean_lean::env::pack_read as pr;
    let dir = std::env::temp_dir().join(format!("slean-pack-one-hash-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let of = |part| lean_types::names::with(name("a"), part);
    let [small, big, bigger, absent] = [
        of(Part::Num(17)),
        of(Part::Big("18446744073709551616")),
        of(Part::Big("18446744073709551617")),
        of(Part::Big("18446744073709551618")),
    ];
    // (to Lean an object is no scalar, and its zeros above the digits count)
    let odd = [&[17][..], &[0, 1, 0]].map(|n| Name::num(name("a"), Nat::object_with(false, n)));
    for one in [&big, &bigger, &absent, &odd[0], &odd[1]] {
        assert_eq!(small.hash(), one.hash());
    }
    let pairs = [(&small, 1), (&big, 2), (&bigger, 3)];
    let pair = |(n, i): (&Name, usize)| Prod::new(n.clone(), Nat::small(i)).into_obj();
    let table = |ext: &str, entries: Vec<Obj>| Prod::new(name(ext), LArray::from_vec(entries));
    let data = lean_types::compat::module_data_mk(
        false,
        LArray::from_vec(vec![]),
        LArray::from_vec(vec![]),
        LArray::from_vec(vec![]),
        LArray::from_vec(vec![]),
        LArray::from_vec(vec![
            table("test.pairs", pairs.map(pair).into()),
            table(
                "test.names",
                vec![small.clone().into_obj(), bigger.clone().into_obj()],
            ),
            table(
                "test.twice",
                [(&small, 1), (&small, 2), (&big, 3)].map(pair).into(),
            ),
        ]),
    );
    let olean = dir.join("M.olean");
    slean_lean::env::module_data::save_module_data(&fp(&olean), &name("M"), &data).unwrap();
    let img = slean_olean::image::Image::open_module(&olean).unwrap();
    std::fs::remove_file(&olean).unwrap();
    let raw = slean_pack::adapter::module_pack(&module("M"), &img, None, Vec::new()).unwrap();
    let pack = slean_pack::raw::Pack::of_bytes(raw).unwrap();
    // (in each order another process's: what was asked for before is kept with the file it's of)
    let orders = [
        [0, 1, 2],
        [0, 2, 1],
        [1, 0, 2],
        [1, 2, 0],
        [2, 0, 1],
        [2, 1, 0],
    ];
    for (i, order) in orders.into_iter().enumerate() {
        let at = dir.join(i.to_string());
        std::fs::create_dir_all(&at).unwrap();
        let of_this = slean_pack::merge::package(&[&pack]).unwrap();
        std::fs::write(at.join(slean_pack::install::CORE), of_this).unwrap();
        let parts = read_in(&at, "M", false, usize::MAX);
        let entries = parts.get(0).unwrap().fst().entries().clone();
        let [of_pairs, of_names, twice] = [0, 1, 2].map(|i| entries.get(i).unwrap().snd().clone());
        assert!(pr::is_deferred_marker(&of_pairs) && pr::is_deferred_marker(&of_names));
        let ask = |n: &Name| {
            let its = pr::named_entry(of_pairs.clone(), n)?;
            Prod::<Name, Nat>::cast_ref(&its).snd().to_small()
        };
        assert_eq!(ask(&absent), None);
        for _ in 0..2 {
            for (n, i) in order.map(|k| pairs[k]) {
                assert_eq!(ask(n), Some(i), "{order:?}");
                assert_eq!(ask(&absent), None, "{order:?}");
                assert_eq!(odd.each_ref().map(ask), [None, None], "{order:?}");
            }
            assert_eq!(
                odd.each_ref().map(|n| pr::has_name(&of_names, n)),
                [false; 2]
            );
            let there = [&small, &big, &bigger, &absent].map(|n| pr::has_name(&of_names, n));
            assert_eq!(there, [true, false, true, false]);
        }
        assert!(pr::is_deferred_marker(&of_pairs) && pr::is_deferred_marker(&of_names));
        // (how many have a name, as the file says it, and then by the entries themselves)
        for waits in [true, false] {
            assert_eq!(pr::is_deferred_marker(&twice), waits);
            let many = [&small, &big, &bigger].map(|n| pr::count_named(twice.clone(), n));
            assert_eq!(many, [2, 1, 0]);
            pr::built(twice.clone());
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// The tables of a module that has these alone, each with a name of its own: as an import finds them in a package's pack in `dir`.
fn tables_that_wait(
    dir: &std::path::Path,
    tables: Vec<Vec<lean_obj::Obj>>,
) -> Vec<lean_obj::LArray<lean_obj::Obj>> {
    use lean_obj::LArray;
    use lean_types::lean::environment::ModuleDataApi as _;
    let table =
        |(i, its)| lean_types::Prod::new(name(&format!("test.t{i}")), LArray::from_vec(its));
    let data = lean_types::compat::module_data_mk(
        false,
        LArray::from_vec(vec![]),
        LArray::from_vec(vec![]),
        LArray::from_vec(vec![]),
        LArray::from_vec(vec![]),
        LArray::from_vec(tables.into_iter().enumerate().map(table).collect()),
    );
    std::fs::create_dir_all(dir).unwrap();
    let olean = dir.join("M.olean");
    slean_lean::env::module_data::save_module_data(&fp(&olean), &name("M"), &data).unwrap();
    let img = slean_olean::image::Image::open_module(&olean).unwrap();
    std::fs::remove_file(&olean).unwrap();
    let raw = slean_pack::adapter::module_pack(&module("M"), &img, None, Vec::new()).unwrap();
    let pack = slean_pack::raw::Pack::of_bytes(raw).unwrap();
    let pack = slean_pack::merge::package(&[&pack]).unwrap();
    std::fs::write(dir.join(slean_pack::install::CORE), pack).unwrap();
    let parts = read_in(dir, "M", false, usize::MAX);
    let entries = parts.get(0).unwrap().fst().entries().clone();
    entries.iter().map(|e| e.snd().clone()).collect()
}

/// spec 017 FR59: in 600 made-up tables of up to 12 entries, of names some of which have one hash, sorted or in any order, with one name once or several times: who asks for a name while the
/// entries wait gets the one that Lean's search by halves comes to in the array that's built of them, or none where that finds none, and so again once names and entries are kept. A search that
/// goes by the hashes as if each were above the one before gives another one, or none, in some of those that aren't sorted.
#[test]
fn a_table_in_any_order_is_asked_as_lean_searches_it() {
    use lean_obj::{Nat, Value as _};
    use lean_types::Prod;
    use slean_base::names::Part;
    use slean_lean::env::pack_read as pr;
    let dir = std::env::temp_dir().join(format!("slean-pack-any-order-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let of = |part| lean_types::names::with(name("a"), part);
    // (`Name.hash` takes every number from 2^64 on for 17)
    let mut names: Vec<Name> = vec![
        Name::anonymous(),
        of(Part::Num(17)),
        of(Part::Big("18446744073709551616")),
        of(Part::Big("18446744073709551617")),
    ];
    names.extend((0..8).map(|i| name(&format!("b.c{i}"))));
    let mut any = slean_base::random::Random::new(1);
    let picked: Vec<Vec<usize>> = (0..600)
        .map(|i| {
            let mut its: Vec<usize> = (0..any.below(13)).map(|_| any.below(names.len())).collect();
            if i % 3 == 0 {
                its.sort_by(|a, b| slean_rt::containers::name::quick_cmp(&names[*a], &names[*b]));
            }
            its
        })
        .collect();
    let tables = picked.iter().enumerate().map(|(i, its)| {
        let pair =
            |(at, n): (usize, &usize)| Prod::new(names[*n].clone(), Nat::small(at)).into_obj();
        match i % 2 {
            0 => its.iter().enumerate().map(pair).collect(),
            _ => its.iter().map(|n| names[*n].clone().into_obj()).collect(),
        }
    });
    let waits = tables_that_wait(&dir, tables.collect());
    // (which entry it is, or whether there's one)
    let ask = |i: usize, entries: &lean_obj::LArray<lean_obj::Obj>, n: &Name| match i % 2 {
        0 => pr::named_entry(entries.clone(), n)
            .map(|its| Prod::<Name, Nat>::cast_ref(&its).snd().to_small()),
        _ => pr::has_name(entries, n).then_some(None),
    };
    let all =
        |i: usize, entries: &_| -> Vec<_> { names.iter().map(|n| ask(i, entries, n)).collect() };
    let (mut waiting, mut unsorted) = (0, 0);
    for (i, entries) in waits.iter().enumerate() {
        waiting += usize::from(pr::is_deferred_marker(entries));
        let (once, again) = (all(i, entries), all(i, entries));
        let whole = all(i, &pr::built(entries.clone()));
        assert_eq!(once, whole, "{:?}", picked[i]);
        assert_eq!(again, whole, "{:?}", picked[i]);
        // (one that's there and that the search misses, or finds at another place than the first one)
        let first = |n: usize| picked[i].iter().position(|its| *its == n);
        let is_first = |(n, found): (usize, &Option<Option<usize>>)| match i % 2 {
            0 => *found == first(n).map(Some),
            _ => found.is_some() == first(n).is_some(),
        };
        unsorted += usize::from(!whole.iter().enumerate().all(is_first));
    }
    assert!(waiting > 500 && unsorted > 100, "{waiting} {unsorted}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 017 FR59: threads that ask at once for the entries of tables that wait, each with name objects of its own and in an order of its own: all of them get one object for each entry, the
/// right one, and so does who asks afterwards; and each name is there for all of them.
#[test]
fn threads_that_ask_at_once_are_given_one_entry() {
    use lean_obj::{Nat, Shared, Value as _};
    use lean_types::Prod;
    use slean_lean::env::pack_read as pr;
    let dir = std::env::temp_dir().join(format!("slean-pack-at-once-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let named = |t: usize, i: usize| name(&format!("t{t}.n{i}"));
    let tables = (0..40).map(|t| {
        let mut its: Vec<(Name, usize)> = (0..50).map(|i| (named(t, i), i)).collect();
        its.sort_by(|a, b| slean_rt::containers::name::quick_cmp(&a.0, &b.0));
        let pair = |(n, i): (Name, usize)| Prod::new(n, Nat::small(i)).into_obj();
        match t % 2 {
            0 => its.into_iter().map(pair).collect::<Vec<_>>(),
            _ => its.into_iter().map(|(n, _)| n.into_obj()).collect(),
        }
    });
    let waits = tables_that_wait(&dir, tables.collect());
    assert!(waits.iter().all(pr::is_deferred_marker));
    let shared: Vec<_> = waits.iter().cloned().map(Shared::new).collect();
    // (where each entry lies, by its table and its number)
    let ask = |by: usize| -> Vec<usize> {
        let mut found = vec![0; 40 * 50];
        for k in 0..40 * 50 {
            let k = (k * 7 + by * 131) % (40 * 50);
            let (t, i) = (k / 50, k % 50);
            let entries = shared[t].clone().into_inner();
            let n = named(t, i);
            assert!(t % 2 == 0 || pr::has_name(&entries, &n));
            assert!(t % 2 == 0 || !pr::has_name(&entries, &named(t + 1, i)));
            if t % 2 == 0 {
                let its = pr::named_entry(entries, &n).expect("an entry");
                assert_eq!(Prod::<Name, Nat>::cast_ref(&its).snd().to_small(), Some(i));
                assert!(*Prod::<Name, Nat>::cast_ref(&its).fst() == n);
                found[k] = its.addr();
            }
        }
        found
    };
    let first = std::sync::Barrier::new(8);
    let at_once = |by| {
        first.wait();
        ask(by)
    };
    let all: Vec<Vec<usize>> = std::thread::scope(|s| {
        let threads: Vec<_> = (0..8)
            .map(|by| {
                s.spawn({
                    let ask = &at_once;
                    move || ask(by)
                })
            })
            .collect();
        threads.into_iter().map(|t| t.join().unwrap()).collect()
    });
    let afterwards = ask(8);
    assert!(all.iter().all(|its| *its == afterwards));
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 027 FR75: which numbers the names `prefix.n` have in entries that wait, for each `prefix` that some name in them has before a number, by the file alone: those that the same
/// entries have once they're there, and nothing is built for it. `_uniq.7259` is one of them, a level variable in a pattern of `grind`'s for `List.length_erase`. Where there are more
/// rows than may be looked at, nobody knows.
#[test]
fn the_numbers_of_names_are_the_same_in_a_file_as_in_what_is_built_of_it() {
    use lean_obj::Value as _;
    use slean_lean::env::pack_read as pr;
    use slean_rt::containers::walked::{Looked, Unsure};
    use std::collections::{BTreeMap, BTreeSet};
    let root = std::env::temp_dir().join(format!("slean-pack-numbers-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(&root).unwrap();
    let modules = [
        ("Init.Data.List.Erase", "Init/Data/List/Erase"),
        ("Init.Data.List.Sublist", "Init/Data/List/Sublist"),
        ("Init.Conv", "Init/Conv"),
    ];
    if core_pack_of(&root, &modules).is_none() {
        return;
    }
    let mut waits: Vec<lean_obj::Obj> = Vec::new();
    for (m, _) in modules {
        use lean_types::lean::environment::ModuleDataApi as _;
        for ir in [false, true] {
            for part in read_in(&root, m, ir, usize::MAX).iter() {
                let of = part.fst().entries().iter().map(|e| e.snd().clone());
                waits.extend(of.filter(pr::is_deferred_marker).map(|e| e.into_obj()));
            }
        }
    }
    let asked = |prefix: &Name, these: &[lean_obj::Obj], most: usize| {
        let mut looked = Looked::new(prefix, 0..0, most);
        let numbers = looked.were_there(these.iter(), pr::numbers_in_files(prefix));
        (numbers, looked.unsure())
    };
    // (the same arrays of the same module's file elsewhere, built: these are other objects, as the file isn't the same)
    let other = root.join("other");
    std::fs::create_dir_all(&other).unwrap();
    let with = [
        modules[0],
        modules[1],
        modules[2],
        ("Init.Util", "Init/Util"),
    ];
    core_pack_of(&other, &with).unwrap();
    let mut built: Vec<lean_obj::Obj> = Vec::new();
    for (m, _) in modules {
        use lean_types::lean::environment::ModuleDataApi as _;
        for ir in [false, true] {
            for part in read_in(&other, m, ir, usize::MAX).iter() {
                let of = part.fst().entries().iter().map(|e| e.snd().clone());
                let of = of.filter(pr::is_deferred_marker);
                built.extend(of.map(|e| pr::built(e).into_obj()));
            }
        }
    }
    assert!(
        waits.len() == built.len() && waits.len() > 100,
        "{}",
        waits.len()
    );
    // All names with a number at their end, by what's before it.
    let mut prefixes: BTreeMap<String, Name> = BTreeMap::new();
    let mut seen = std::collections::HashSet::new();
    let mut todo: Vec<&lean_obj::Obj> = built.iter().collect();
    while let Some(o) = todo.pop() {
        if o.is_scalar() || !seen.insert(o.addr()) {
            continue;
        }
        if let Some(c) = o.ctor() {
            if c.tag() == 2 && c.scalar_size() == 8 && c.field(1).unbox().is_some() {
                let prefix = Name::cast_ref(c.field(0));
                prefixes.insert(lean_types::names::kept(prefix).to_string(), prefix.clone());
            }
            todo.extend(c.own_fields());
        } else if o.is_array() {
            todo.extend(lean_obj::LArray::<lean_obj::Obj>::cast_ref(o).iter());
        }
    }
    prefixes.insert("none".into(), name("no.such.name"));
    assert!(prefixes.len() > 50, "{}", prefixes.len());
    let mut told = 0;
    for (text, prefix) in &prefixes {
        let (by_file, by_objects) = (
            asked(prefix, &waits, usize::MAX),
            asked(prefix, &built, usize::MAX),
        );
        assert_eq!(by_file.1, None, "{text}");
        assert_eq!(by_file, by_objects, "{text}");
        told += by_file.0.map_or(0, |its| its.len());
    }
    assert!(
        told > prefixes.len(),
        "{told} numbers of {}",
        prefixes.len()
    );
    let waits_still = |e| pr::is_deferred_marker(lean_obj::LArray::<lean_obj::Obj>::cast_ref(e));
    assert!(waits.iter().all(waits_still));
    let uniq = asked(&name("_uniq"), &waits, usize::MAX)
        .0
        .expect("its numbers");
    // (what official Lean 4.34.1 says of the levels in `grind`'s patterns for `List.length_erase` and `List.sublist_append_left`)
    assert!(uniq.contains(&7259) && uniq.contains(&6098), "{uniq:?}");
    assert_eq!(
        asked(&name("no.such.name"), &waits, usize::MAX).0,
        Some(BTreeSet::new())
    );
    for most in [0, 1, 1000] {
        let nobody_knows = (None, Some(Unsure::TooMany));
        assert_eq!(asked(&name("_uniq"), &waits, most), nobody_knows);
    }
    let _ = std::fs::remove_dir_all(&root);
}

/// spec 017 FR46: the REPL's `.slean` pickle (`pickleTo` a path not ending in `.olean`) is a module pack
/// that holds any value, not only a module's data, and gives it back: here a tuple with a module's
/// constants and their names. (Until Dec 22, 2026 this test saved a module's data, and no pickle, which
/// is a tuple, could be written.)
#[test]
fn a_pickle_is_a_module_pack_read_back() {
    use lean_types::ProdApi as _;
    use lean_types::lean::environment::ModuleDataApi as _;
    let Some(stock) = slean_test_env::stock_lean() else {
        return;
    };
    let lib = stock.join("lib/lean");
    let dir = std::env::temp_dir().join(format!("slean-pickle-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let read = slean_lean::env::module_data::read_module_data(&fp(&lib.join("Init/Coe.olean")))
        .expect("Init.Coe's data");
    let data = read.fst();
    let path = dir.join("state.slean");
    let tuple = lean_types::Prod::new(
        data.const_names().clone(),
        lean_types::Prod::new(lean_obj::Nat::small(41), data.constants().clone()),
    );
    let value = tuple.into_obj();
    slean_lean::env::native_slean::save_object(&path, &name("REPL.pickle"), value).expect("saved");
    let bytes = std::fs::read(&path).unwrap();
    assert!(slean_pack::raw::is_pack(&bytes), "a pack");
    let (back, _region) = slean_lean::env::native_slean::read_object(&path).expect("read back");
    type Names = lean_obj::LArray<Name>;
    type Constants = lean_obj::LArray<lean_types::lean::declaration::ConstantInfo>;
    let back =
        lean_types::Prod::<Names, lean_types::Prod<lean_obj::Nat, Constants>>::from_obj(back);
    // The names by their hashes (Lean's `Name.hash`, of their components).
    let hashes = |names: &Names| names.iter().map(|n| n.hash()).collect::<Vec<u64>>();
    assert_eq!(hashes(back.fst()), hashes(data.const_names()));
    assert_eq!(back.snd().fst().to_small(), Some(41));
    let values = |cs: &Constants| -> Vec<Vec<Name>> {
        cs.iter()
            .map(|c| {
                let v = slean_lean::data::vocab::declaration::to_constant_val(c);
                slean_lean::data::util::fold_consts::constants(
                    lean_types::lean::declaration::ConstantValApi::r#type(&v),
                )
            })
            .collect()
    };
    assert_eq!(values(back.snd().snd()), values(data.constants()));
    assert!(!data.const_names().is_empty());
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 017 FR58: what two threads build of one pack has one object for each thing that both need, though no term of the one
/// is a term of the other: a list of levels, metadata, and the syntax in it. (Each thread had its own of these three, so how
/// much the objects of an import share varied from run to run.)
#[test]
fn what_two_threads_build_of_a_pack_shares_what_both_need() {
    use lean_obj::{LArray, Obj, Value as _};
    use lean_types::Prod;
    use lean_types::init::prelude::{SourceInfo, Syntax};
    use lean_types::lean::data::kv_map::{DataValue, KVMap};
    use lean_types::lean::declaration::{AxiomVal, ConstantInfo, ConstantVal};
    use lean_types::lean::expr::Expr;
    use lean_types::lean::level::Level;
    let dir = std::env::temp_dir().join(format!("slean-pack-two-threads-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    // The module `m`: `x : (mdata {of := `(token)} c.{u})`.
    let pack = |m: &str, x: &str, of: &str, c: &str| {
        let token = Syntax::atom(SourceInfo::none(), LString::new("token"));
        let data = Prod::new(name(of), DataValue::of_syntax(token));
        let levels = List::cons(Level::param(name("u")), List::nil());
        let term = Expr::r#const(name(c), levels);
        let term = Expr::mdata(KVMap::mk(List::cons(data, List::nil())), term);
        let val = ConstantVal::mk(name(x), List::cons(name("u"), List::nil()), term);
        let info = ConstantInfo::axiom_info(AxiomVal::mk(val, false));
        let data = lean_types::compat::module_data_mk(
            false,
            LArray::from_vec(vec![]),
            LArray::from_vec(vec![name(x)]),
            LArray::from_vec(vec![info]),
            LArray::from_vec(vec![]),
            LArray::from_vec(vec![]),
        );
        let olean = dir.join(format!("{m}.olean"));
        slean_lean::env::module_data::save_module_data(&fp(&olean), &name(m), &data).unwrap();
        let img = slean_olean::image::Image::open_module(&olean).unwrap();
        std::fs::remove_file(&olean).unwrap();
        let raw = slean_pack::adapter::module_pack(&module(m), &img, None, Vec::new()).unwrap();
        slean_pack::raw::Pack::of_bytes(raw).unwrap()
    };
    let same_data = [pack("A", "a", "k", "c"), pack("B", "b", "k", "d")];
    let other_data = pack("C", "c", "l", "e");
    let packs = [&same_data[0], &same_data[1], &other_data];
    let raw = slean_pack::merge::package(&packs).unwrap();
    std::fs::write(dir.join(slean_pack::install::CORE), raw).unwrap();

    // Each module by a thread of its own, one after the other, the first ones' tables there until the last is done: where the
    // list of levels, the metadata and the syntax of the module's constant are.
    let (turn, done) = (std::sync::Mutex::new(()), std::sync::Barrier::new(3));
    let built = std::thread::scope(|s| {
        let of = |m: &'static str| {
            let (dir, turn, done) = (&dir, &turn, &done);
            s.spawn(move || {
                let first = turn.lock().unwrap();
                let parts = read_in(dir, m, false, 1);
                drop(first);
                done.wait();
                fn at<'a>(o: &'a Obj, fields: &[usize]) -> &'a Obj {
                    let field = |o: &'a Obj, &i: &usize| o.ctor().expect("a constructor").field(i);
                    fields.iter().fold(o, field)
                }
                let constants = parts.get(0).unwrap().fst().constants().clone();
                // (`axiomInfo` of a value of a `ConstantVal`, whose type is `Expr.mdata`)
                let term = at(constants.get(0).unwrap().as_obj(), &[0, 0, 2]).clone();
                // (the metadata is a list of pairs of a name and `DataValue.ofSyntax`)
                let parts = [
                    at(&term, &[1, 1]),
                    at(&term, &[0]),
                    at(&term, &[0, 0, 1, 0]),
                ];
                let parts = parts.map(|o| o.addr());
                slean_lean::env::pack_read::release_open();
                parts
            })
        };
        ["A", "B", "C"].map(of).map(|t| t.join().unwrap())
    });
    let [a, b, c] = built;
    assert_eq!(a, b, "its levels, its metadata and its syntax");
    assert_eq!((a[0], a[2]), (c[0], c[2]), "its levels and its syntax");
    assert_ne!(a[1], c[1], "other metadata");
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 017 FR54, FR58: concurrent readers opening the same package pack across threads share ONE
/// process-wide `SharedMemo` (with 512-slot chunks and 8-byte cells), build
/// each module's parts once via single-flight claiming (every thread receives the exact same
/// persistent `ModuleData` object), and drop the `SharedMemo` completely once every reader calls
/// `release_open()`.
#[test]
fn concurrent_package_pack_readers_share_one_memo_and_drop_it_on_release() {
    use lean_obj::Value as _;
    use slean_olean::image::{Image, Part};
    use slean_olean::writer::{Child, Compactor, Node, ObjGraph};

    struct EmptyModule;
    impl ObjGraph for EmptyModule {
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

    let make_mod = |dotted: &str, tag: u64| -> slean_pack::raw::Pack {
        let version = format!("4.0.{}", tag);
        let bytes = Compactor::new(0x1000_0000)
            .write_part(
                &EmptyModule,
                Child::Obj(0),
                &version,
                slean_base::lean_release::GITHASH,
                slean_olean::header::FLAG_GMP,
                2,
            )
            .unwrap();
        let img = Image::from_parts(vec![
            Part::from_vec(PathBuf::from(format!("{dotted}.olean")), bytes).unwrap(),
        ])
        .unwrap();
        let raw = slean_pack::adapter::module_pack(&module(dotted), &img, None, vec![]).unwrap();
        slean_pack::raw::Pack::of_bytes(raw).unwrap()
    };

    let dir = std::env::temp_dir().join(format!("slean-shared-memo-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let m1 = make_mod("SharedDemo.A", 11);
    let m2 = make_mod("SharedDemo.B", 22);
    let pkg_bytes = slean_pack::merge::package(&[&m1, &m2]).unwrap();
    let file = dir.join(slean_pack::install::CORE);
    std::fs::write(&file, &pkg_bytes).unwrap();
    let pack = slean_pack::install::open(&file).unwrap().key();

    slean_lean::env::pack_read::release_open();
    let there = || slean_lean::env::pack_read::shares_a_memo(pack);
    assert!(!there(), "nobody has read it");

    // 8 concurrent threads open the same package pack and read both modules simultaneously:
    // barrier keeps all 8 threads holding their `PackMat` open at the same time so we verify
    // its `SharedMemo` is live across all 8 threads, then all 8 release and drop it. (What a thread sees it
    // hands on: one that ended here would leave the others waiting for it.)
    let threads = 8usize;
    let barrier_open = std::sync::Arc::new(std::sync::Barrier::new(threads));
    let barrier_checked = std::sync::Arc::new(std::sync::Barrier::new(threads));
    let seen: Vec<(bool, (usize, usize))> = std::thread::scope(|s| {
        let mut hs = Vec::with_capacity(threads);
        for _ in 0..threads {
            let dir = dir.clone();
            let b_open = barrier_open.clone();
            let b_chk = barrier_checked.clone();
            hs.push(s.spawn(move || {
                slean_rt::init::lean_initialize_thread();
                let a = read_in(&dir, "SharedDemo.A", false, 3);
                let b = read_in(&dir, "SharedDemo.B", false, 3);
                let a_addr = a.get(0).unwrap().as_obj().addr();
                let b_addr = b.get(0).unwrap().as_obj().addr();
                b_open.wait();
                let live = there();
                b_chk.wait();
                slean_lean::env::pack_read::release_open();
                slean_rt::init::lean_finalize_thread();
                (live, (a_addr, b_addr))
            }));
        }
        hs.into_iter().map(|h| h.join().unwrap()).collect()
    });

    let (live, addrs): (Vec<bool>, Vec<(usize, usize)>) = seen.into_iter().unzip();
    assert_eq!(
        live,
        vec![true; threads],
        "the pack's SharedMemo, while they read"
    );
    // Every thread received the exact same persistent ModuleData objects (single-flight build): from ONE process-wide SharedMemo.
    for &(a_addr, b_addr) in &addrs[1..] {
        assert_eq!(a_addr, addrs[0].0, "SharedDemo.A built once across threads");
        assert_eq!(b_addr, addrs[0].1, "SharedDemo.B built once across threads");
    }
    assert!(
        !there(),
        "SharedMemo must be freed immediately once all concurrent readers release_open()"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 017 FR72: an object of a kernel environment's shape that has a name where that has its constants is none, so whoever reads its fields
/// has nothing built that the imports left. A name has the shape of the two maps, but for its constructor's number.
#[test]
fn an_object_that_begins_with_a_name_is_no_environment() {
    use lean_obj::{Kind, LString, Obj};
    use lean_types::init::prelude::Name;
    use lean_types::lean::data::s_map::kinds::SMap;
    use lean_types::lean::environment::kinds::KernelEnvironment;
    use slean_lean::env::environment::is_kernel_env;
    // (one that begins with `first`)
    let of_shape = |(objects, scalars): (u8, usize), first: Obj| {
        let more = std::iter::repeat_with(|| Obj::boxed(0));
        let fields = std::iter::once(first).chain(more).take(objects.into());
        Obj::new_ctor_from(0, fields.collect::<Vec<_>>(), &vec![0; scalars])
    };
    let environment = |constants: Obj| of_shape(KernelEnvironment::STRUCTURE, constants);
    let maps = of_shape(<SMap<Obj, Obj>>::STRUCTURE, Obj::boxed(0));
    assert!(is_kernel_env(&environment(maps)));
    let a = || Name::str(Name::anonymous(), LString::new("a"));
    for name in [a(), Name::str(a(), LString::new("b"))] {
        assert!(!is_kernel_env(&environment(name.into_obj())));
    }
}

/// spec 017 FR54: what a pack holds is listed by the path that its file would have in the directory, with the system's separator between all of its parts, so that
/// a program that walks the directory, which finds what the pack stands for there (FR45), and asks for its modules too, is told of the same paths, each once. (On
/// Windows they were listed with `/` as well, so `findAllWithExt` had each module of Lean's own library twice: a real Windows, Dec 29, 2026.)
#[test]
fn a_packs_modules_are_listed_by_the_paths_of_their_files() {
    let dir = std::env::temp_dir().join(format!("slean-paths-of-a-pack-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let modules = [("Init.Prelude", "Init/Prelude"), ("Init.Coe", "Init/Coe")];
    if core_pack_of(&dir, &modules).is_none() {
        return;
    }
    let sp = lean_types::List::from_vec(vec![fp(&dir)]);
    let found =
        slean_lean::data::util::path::find_all_with_ext(&sp, LString::new("olean")).unwrap();
    let mut found: Vec<String> = found
        .iter()
        .map(|f| f.to_string().as_str().into())
        .collect();
    found.sort();
    let of = |m: &str| dir.join("Init").join(m).display().to_string();
    assert_eq!(found, [of("Coe.olean"), of("Prelude.olean")]);
    // (Windows lets nobody remove a file that is mapped, as the pack is)
    let _ = std::fs::remove_dir_all(&dir);
}
