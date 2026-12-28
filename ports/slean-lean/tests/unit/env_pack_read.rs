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
use slean_lean::env::pack_read::{
    Parts, find_module, is_package_pack, open_pack, package_modules, read,
};
use slean_pack::adapter::held_part_pack;
use slean_pack::held::{Found, Held, module_in, row_of};
use std::path::{Path, PathBuf};

pub(crate) fn fp(p: &Path) -> FilePath {
    FilePath::mk(LString::new(&p.to_string_lossy()))
}

/// Whose turn it is of the tests that walk modules of one name, each in a directory of its own: a walk goes to where the last one found
/// a module as long as that's there (`held_by_packs`), and a test takes its directory away at its end.
pub(crate) static WALKS: std::sync::Mutex<()> = std::sync::Mutex::new(());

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
fn own_pack(dir: &Path, m: &str, rel: &str) -> Option<PathBuf> {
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
    assert!(is_package_pack(&core));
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
    use slean_lean::env::pack_read::{build_ahead, release_open};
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
    let [data, _] = build_ahead(&path, row, [usize::MAX; 2]).expect("the build ahead");
    assert_eq!(data, 2, "the server and private parts built ahead");
    assert_eq!(
        build_ahead(&path, row, [usize::MAX; 2]).expect("again"),
        [0, 0],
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

/// spec 017 FR58: a module in a pack that an import comes to behind one in `.olean` files is built with all that it imports
/// there, on as many threads as a header's own imports, not one by one as the import comes to them; and nothing else is. What the import
/// has gone through it doesn't go through again: that it isn't built yet means that another import builds it. (Of 96 modules built at
/// once each asked for all of Lean's library again at every module of it that another one was building.)
#[test]
fn a_module_behind_olean_files_is_built_with_what_it_imports() {
    use lean_types::lean::environment::OLeanLevel::Private;
    use slean_lean::env::import_needs::{Asks, Takes};
    use slean_lean::env::pack_read::{Gone, build_ahead, build_from, release_open};
    let _turn = WALKS.lock().unwrap_or_else(|e| e.into_inner());
    let dir = std::env::temp_dir().join(format!("slean-pack-behind-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let modules = [
        ("Init.Prelude", "Init/Prelude"),
        ("Init.Coe", "Init/Coe"),
        ("Init.Notation", "Init/Notation"),
        ("Init.Tactics", "Init/Tactics"),
        ("Init.SizeOf", "Init/SizeOf"),
    ];
    let Some(path) = core_pack_of(&dir, &modules) else {
        return;
    };
    let held = |m: &str| held_in(&dir, m).expect("the pack has it");
    let find = |m: &Name| {
        use slean_init::core_data::init::data::to_string::name::name_to_string;
        let m = name_to_string(m.clone(), false);
        Ok(Some((path.clone(), held(m.as_str()).row())))
    };
    let asks = Asks {
        level: Private,
        signatures: false,
    };
    let all = Takes::at_first(false);
    let gone = Gone::default();
    let build = |m: &str, takes| {
        if let Err(e) = build_from(&module(m), &held(m), takes, asks, &find, &gone) {
            let said = slean_init::system::init::system::io_error::to_string(e);
            panic!("{m} isn't built: {}", said.as_str());
        }
    };
    // (how many parts are left to build, which it does)
    let left = |m: &str| build_ahead(&path, held(m).row(), [usize::MAX; 2]).unwrap()[0];
    build("Init.Notation", all);
    assert_eq!(
        ["Init.Prelude", "Init.Coe", "Init.Notation"].map(left),
        [0; 3]
    );
    let less = Takes { all: false, ..all };
    let through = ["Init.Tactics", "Init.SizeOf"].map(|m| (module(m), less));
    gone.borrow_mut().extend(through);
    build("Init.Tactics", less);
    assert_eq!(left("Init.Tactics"), 3);
    build("Init.SizeOf", all);
    assert_eq!(left("Init.SizeOf"), 0, "it takes more of it than before");
    release_open();
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 017 FR58: why a module can't be built ahead is said as an import says it, whichever thread met it: which file it is, and what's wrong there.
#[test]
fn what_the_build_ahead_can_t_read_is_named() {
    use lean_types::lean::environment::OLeanLevel::Private;
    use slean_lean::env::import_needs::{Asks, Takes};
    use slean_lean::env::pack_read::{build_from, release_open};
    use slean_pack::format::{CONST_ROW_LEN, SectionKind};
    let _turn = WALKS.lock().unwrap_or_else(|e| e.into_inner());
    let dir = std::env::temp_dir().join(format!("slean-pack-unread-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let Some(path) = core_pack(&dir) else {
        return;
    };
    // Every constant has a kind that there isn't, in a pack that says so of itself: whoever opens it, and reads what its modules import, finds nothing wrong.
    let mut raw = std::fs::read(&path).unwrap();
    let pack = slean_pack::raw::Pack::of_bytes(raw.clone()).unwrap();
    let (constants, _) = pack.section(SectionKind::Const).unwrap();
    let from = constants.as_ptr().addr() - pack.bytes().as_ptr().addr();
    let rows = raw[from..from + constants.len()].chunks_mut(CONST_ROW_LEN);
    // (its kind lies behind its name's 32 bits)
    rows.for_each(|row| row[4] = 0xff);
    std::fs::write(&path, slean_pack::write::sealed_again(raw)).unwrap();
    let held = |m: &str| held_in(&dir, m).expect("the pack has it");
    let find = |m: &Name| {
        use slean_init::core_data::init::data::to_string::name::name_to_string;
        let m = name_to_string(m.clone(), false);
        Ok(Some((path.clone(), held(m.as_str()).row())))
    };
    let asks = Asks {
        level: Private,
        signatures: false,
    };
    let (m, all, gone) = ("Init.Coe", Takes::at_first(false), Default::default());
    let e = build_from(&module(m), &held(m), all, asks, &find, &gone).expect_err("it's damaged");
    let said = slean_init::system::init::system::io_error::to_string(e);
    let names_it = format!("failed to read '{}': ", path.display());
    let said = said.as_str();
    assert!(said.starts_with(&names_it), "{said}");
    release_open();
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 017 FR58: a module's own pack is the caller's alone, and gone once the module is built, as no other module
/// reads it: kept until the import's end, the tables of Mathlib's 8,731 took 2 GB.
#[test]
fn the_build_ahead_lets_go_of_a_module_s_own_pack() {
    use slean_lean::env::pack_read::{PackMat, build_ahead, open_packs, release_open};
    let dir = std::env::temp_dir().join(format!("slean-pack-ahead-own-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let Some(own) = own_pack(&dir, "Init.Coe", "Init/Coe") else {
        return;
    };
    release_open();
    let [data, _] = build_ahead(&own, 0, [usize::MAX; 2]).expect("the build ahead");
    assert_eq!(data, 3, "its three data parts");
    assert_eq!(open_packs(), 0);
    let alone = PackMat::open(&own).expect("the pack opens");
    assert_eq!((std::rc::Rc::strong_count(&alone), open_packs()), (1, 0));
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
    use lean_types::lean::environment::ModuleDataApi as _;
    let dir = std::env::temp_dir().join(format!("slean-pack-ir-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    if prelude_pack(&dir, ("Init.SizeOf", "Init/SizeOf")).is_none() {
        return;
    }
    let ir = read_in(&dir, "Init.Prelude", true, 2);
    let last = ir.iter().last().expect("stock Lean's IR parts");
    let markers: Vec<_> = last
        .fst()
        .entries()
        .iter()
        .filter(|e| slean_lean::env::pack_read::is_deferred_marker(e.snd()))
        .map(|e| e.snd().clone())
        .collect();
    assert_eq!(markers.len(), 1, "the IR declarations alone are deferred");
    let built = slean_lean::env::pack_read::built(markers[0].clone());
    assert!(!built.is_empty());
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
    use lean_types::lean::environment::ModuleDataApi as _;
    use slean_ir::decode::{Decoder, LiveObj, View as _};
    use slean_ir::packobj::{PackObj, PackSrc};
    use slean_pack::format::Ref;
    let dir = std::env::temp_dir().join(format!("slean-pack-ir-decode-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    if prelude_pack(&dir, ("Init.Tactics", "Init/Tactics")).is_none() {
        return;
    }
    let ir = read_in(&dir, "Init.Prelude", true, 2);
    let last = ir.iter().last().expect("stock Lean's IR parts");
    let marker = last
        .fst()
        .entries()
        .iter()
        .map(|e| e.snd().clone())
        .find(|e| slean_lean::env::pack_read::is_deferred_marker(e))
        .expect("the IR declarations deferred");
    let src = PackSrc::open(&dir.join(slean_pack::install::CORE)).expect("the pack");
    let (tt, values) = src.views().unwrap();
    let at = |r| PackObj {
        src: &src,
        tt,
        values,
        r,
    };
    let module = src.module_row(&slean_ir::name::Name::from_dotted("Init.Prelude"));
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
    use lean_types::lean::environment::ModuleDataApi as _;
    let dir = std::env::temp_dir().join(format!("slean-pack-ir-one-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let Some(pack) = prelude_pack(&dir, ("Init.Core", "Init/Core")) else {
        return;
    };
    let ir = read_in(&dir, "Init.Prelude", true, 2);
    let last = ir.iter().last().expect("stock Lean's IR parts");
    let marker = last
        .fst()
        .entries()
        .iter()
        .map(|e| e.snd().clone())
        .find(|e| slean_lean::env::pack_read::is_deferred_marker(e))
        .expect("the IR declarations deferred");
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
    assert!(before.is_empty() && waiting > 1000);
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
    let [waits] = &deferred()[..] else {
        panic!("the IR declarations wait")
    };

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
    assert!(entries_wait_in(&states, || &[2, 5]));
    assert!(entries_wait_in(&states, || &[5, 40]));
    assert!(!entries_wait_in(&states, || &[2, 4, 6, 40]));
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
        assert!(!entries_wait_in(&other, || &[2, 5]), "{other:?}");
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
            assert_eq!(deferred().len(), 1, "field {n}: {value:?}");
        }
    }
    before_read(last, None, entries.as_obj());
    assert_eq!(deferred().len(), 0);
    assert!(built(LArray::from_obj(waits.clone())).len() > 1000);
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
    let alone = slean_base::env::SLEAN_INTERNAL_TEST_ALONE;
    if !alone.is_set() {
        let test = "env_pack_read::what_waits_is_built_where_a_constant_s_states_are_not_there_yet";
        let ran = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", test, "--nocapture"])
            .env(alone.name, "1")
            .output()
            .unwrap();
        let said = String::from_utf8_lossy(&ran.stdout);
        assert!(ran.status.success() && said.contains("1 passed"), "{ran:?}");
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
    use lean_types::lean::environment::ModuleDataApi as _;
    use slean_lean::env::pack_read::{built, find_deferred, release_open};
    let dir = std::env::temp_dir().join(format!("slean-pack-ir-names-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    // two packs of the same declarations: the names are read from the entries of one, built whole,
    // and looked up in the other
    let entries_of = |at: &str, with| {
        let at = dir.join(at);
        std::fs::create_dir_all(&at).unwrap();
        prelude_pack(&at, with)?;
        let ir = read_in(&at, "Init.Prelude", true, 2);
        let entries = ir.iter().last()?.fst().entries().clone();
        entries
            .iter()
            .map(|e| e.snd().clone())
            .find(|e| slean_lean::env::pack_read::is_deferred_marker(e))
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

/// spec 017 FR58: what the walk before an import reads of the modules packs hold, the modules each imports, is
/// read once a process: sessions that walk the same closure after the first hold no more for it. Each
/// module of a `lake build` read the names again, and let go of them without freeing them.
#[test]
fn a_closure_walked_before_is_not_read_again() {
    use lean_types::lean::environment::OLeanLevel::Private;
    use slean_lean::env::import_needs::{Asks, Takes};
    use slean_lean::env::pack_read::{held_by_packs, release_open};
    use slean_olean_abi::reader::Imported;
    let _turn = WALKS.lock().unwrap_or_else(|e| e.into_inner());
    let dir = std::env::temp_dir().join(format!("slean-pack-walk-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let modules = [
        ("Init.Prelude", "Init/Prelude"),
        ("Init.Notation", "Init/Notation"),
        ("Init.Coe", "Init/Coe"),
        ("Init.Tactics", "Init/Tactics"),
    ];
    let Some(path) = core_pack_of(&dir, &modules) else {
        return;
    };
    let walk = || {
        crate::env_fs_view::in_session(|| {
            let find = |m: &Name| {
                let pack = open_pack(&path)?;
                let row = row_of(&pack, &lean_types::names::kept(m));
                Ok(row.map(|row| (path.clone(), row)))
            };
            let imports = ["Init.Tactics", "Init.Coe"].map(|m| Imported {
                module: module(m),
                import_all: false,
                is_exported: true,
                is_meta: false,
            });
            let asks = Asks {
                level: Private,
                signatures: false,
            };
            let held = held_by_packs(&imports, Takes::at_first(false), asks, &find);
            let held = held.expect("the pack holds them");
            assert_eq!(held.len(), modules.len());
        });
        release_open();
    };
    // what this thread's heaps hold
    let held = || {
        let heaps = slean_rt::alloc::heap_stats().heaps;
        let me = heaps.iter().find(|h| h.mine).expect("this thread's").tid;
        let mine = heaps.iter().filter(|h| h.tid == me);
        mine.map(|h| h.usage.live).sum::<usize>()
    };
    walk();
    let before = held();
    for _ in 0..200 {
        walk();
    }
    let grown = held().saturating_sub(before);
    assert!(grown < 4096, "{grown} bytes for 200 walks");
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
                .filter(|(_, es)| pr::is_deferred_marker(es))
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
