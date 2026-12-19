//! slean_lean::env::pack_read: a package pack's modules as its search-path directory's (spec 017
//! FR54): listed by `findAllWithExt`, found under their `.olean` paths, named by `lean --deps`.

use lean_obj::LString;
use lean_types::List;
use lean_types::init::prelude::{Name, NameApi as _};
use lean_types::init::system::file_path::{FilePath, FilePathApi as _};
use lean_types::prelude::*;
use slean_lean::env::native_slean::deps_file;
use slean_lean::env::pack_read::{holder_of, is_package_pack, package_modules, part_holder};
use std::path::{Path, PathBuf};
use std::sync::Arc;

fn fp(p: &Path) -> FilePath {
    FilePath::mk(LString::new(&p.to_string_lossy()))
}

fn name(dotted: &str) -> Name {
    dotted
        .split('.')
        .fold(Name::anonymous(), |n, c| Name::str(n, LString::new(c)))
}

/// A package pack of two of stock Lean's core modules (`LEAN_SYSROOT`'s), written as `dir`'s
/// `core.slean`; `None` without a stock Lean.
fn core_pack(dir: &Path) -> Option<PathBuf> {
    let lib = std::env::var_os("LEAN_SYSROOT")
        .map(|p| PathBuf::from(p).join("lib/lean"))
        .filter(|l| l.join("Init/Prelude.olean").is_file())?;
    let mut packs = Vec::new();
    for (m, rel) in [("Init.Prelude", "Init/Prelude"), ("Init.Coe", "Init/Coe")] {
        let olean = lib.join(format!("{rel}.olean"));
        let img = slean_olean::image::Image::open_module(&olean).ok()?;
        let sig = olean.with_extension("ir.sig");
        let ir = sig.is_file().then(|| {
            slean_olean::image::Image::open_chain(&[sig.clone(), olean.with_extension("ir")])
                .expect("its IR parts")
        });
        let p = slean_pack::adapter::module_pack(m, &img, ir.as_ref(), Vec::new()).ok()?;
        packs.push(slean_pack::raw::Pack::open(Arc::new(p)).ok()?);
    }
    let refs: Vec<&slean_pack::raw::Pack> = packs.iter().collect();
    let raw = slean_pack::merge::package(&refs).ok()?;
    let path = dir.join(slean_pack::install::CORE);
    std::fs::write(&path, raw).ok()?;
    Some(path)
}

/// spec 017 FR54: a directory's package pack holds its modules for every reader that asks for
/// them by their `.olean` paths: they are listed as that directory's modules (the pack itself is
/// none), found as the pack's (a module it lacks is not), and `lean --deps` names the pack, the
/// file a `make` rule built from the list can see (spec 017 FR44).
#[test]
fn a_package_pack_s_modules_are_its_directory_s() {
    let dir = std::env::temp_dir().join(format!("slean-pack-read-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let Some(core) = core_pack(&dir) else {
        eprintln!("skipped: no stock Lean (LEAN_SYSROOT)");
        return;
    };
    assert!(is_package_pack(&core));
    let mut listed = package_modules(&dir);
    listed.sort();
    assert_eq!(listed, ["Init/Coe", "Init/Prelude"]);
    let prelude = dir.join("Init/Prelude.olean");
    assert_eq!(holder_of(&prelude), Some(core.clone()));
    assert_eq!(holder_of(&dir.join("Init/Data.olean")), None);
    // spec 017 FR45: each part file the module has is served from the pack (`pathExists`,
    // `IO.FS.metadata`), and only those.
    let lib = PathBuf::from(std::env::var_os("LEAN_SYSROOT").unwrap()).join("lib/lean");
    for suffix in [
        ".olean",
        ".olean.server",
        ".olean.private",
        ".ir.sig",
        ".ir",
    ] {
        let has = lib.join(format!("Init/Prelude{suffix}")).is_file();
        let served = part_holder(&dir.join(format!("Init/Prelude{suffix}")));
        assert_eq!(served, has.then(|| core.clone()), "Init/Prelude{suffix}");
    }
    assert_eq!(part_holder(&dir.join("Init/Data.olean")), None);
    let named = deps_file(&name("Init.Prelude"), &fp(&prelude));
    assert_eq!(named.to_string().as_str(), core.to_string_lossy());
    // `findAllWithExt sp "olean"`: the pack's modules at their `.olean` paths, the pack none.
    let sp = List::from_vec(vec![fp(&dir)]);
    let found =
        slean_lean::data::util::path::find_all_with_ext(&sp, LString::new("olean")).unwrap();
    let found: Vec<String> = found
        .iter()
        .map(|f| f.to_string().as_str().to_owned())
        .collect();
    assert!(
        found.contains(&prelude.to_string_lossy().into_owned()),
        "{found:?}"
    );
    assert!(
        found.iter().all(|f| !f.ends_with("/core.olean")),
        "{found:?}"
    );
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
        eprintln!("skipped: no stock Lean (LEAN_SYSROOT)");
        return;
    }
    let parts = slean_lean::env::pack_read::read_package(&dir, &name("Init.Prelude"), false, 3)
        .expect("the pack holds it")
        .expect("its parts");
    assert!(parts.len() > 0);
    assert_eq!(slean_lean::env::pack_read::open_packs(), 1);
    slean_lean::elab::import::release_packs();
    assert_eq!(slean_lean::env::pack_read::open_packs(), 0);
    let _ = std::fs::remove_dir_all(&dir);
}
