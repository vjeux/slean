//! slean_lean::env::pack_read (spec 017 FR54): a module pack's parts built as Lean objects, and a
//! package pack's modules as its search-path directory's: listed by `findAllWithExt`, found under
//! their `.olean` paths, named by `lean --deps`.

use lean_obj::LString;
use lean_types::List;
use lean_types::OptionApi as _;
use lean_types::ProdApi as _;
use lean_types::init::prelude::{Name, NameApi as _};
use lean_types::init::system::file_path::{FilePath, FilePathApi as _};
use lean_types::lean::environment::ModuleDataApi as _;
use lean_types::prelude::*;
use slean_lean::env::native_slean::deps_file;
use slean_lean::env::pack_read::{holder_of, is_package_pack, package_modules, part_holder};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::Once;

fn init() {
    static INIT: Once = Once::new();
    // SAFETY: initializes slean-rt once for the test process.
    INIT.call_once(|| unsafe { slean_rt::lean::lean_initialize_runtime_module() });
}

fn lib_lean() -> PathBuf {
    let root = match std::env::var_os("LEAN_SYSROOT") {
        Some(p) => PathBuf::from(p),
        None => {
            let out = std::process::Command::new("lean")
                .arg("--print-prefix")
                .output()
                .expect("Lean toolchain not found: set LEAN_SYSROOT or put `lean` on PATH");
            PathBuf::from(String::from_utf8(out.stdout).unwrap().trim())
        }
    };
    root.join("lib").join("lean")
}

/// spec 017 FR54: the parts a module pack's reader builds carry v4.37's constant tries
/// (`constTrie?`, `extraConstTrie?`), which the pack does not store and `finalizeImport` reads
/// with `get!`. Without them the import would hold none of the module's constants. Each part's
/// tree finds every constant of the part.
#[test]
fn a_module_packs_parts_have_their_constant_tries() {
    init();
    let olean = lib_lean().join("Init").join("Coe.olean");
    let img = slean_olean::image::Image::open_module(&olean).unwrap();
    let pack = slean_pack::adapter::module_pack("Init.Coe", &img, None, Vec::new()).unwrap();
    let tmp = std::env::temp_dir().join(format!("slean-pack-read-{}", std::process::id()));
    std::fs::create_dir_all(tmp.join("Init")).unwrap();
    let own = tmp.join("Init").join("Coe.slean");
    std::fs::write(&own, pack).unwrap();
    let parts = slean_lean::env::pack_read::read_parts(&own, false, usize::MAX).unwrap();
    assert!(!parts.is_empty());
    let mut found = 0;
    for p in parts.iter() {
        let md = p.fst();
        let trie = md
            .const_trie_q()
            .get()
            .expect("the part's constTrie?")
            .clone()
            .into_obj();
        assert!(md.extra_const_trie_q().get().is_some(), "extraConstTrie?");
        for n in md.const_names().iter() {
            let r = slean_lean::env::const_trie::const_trie_find(&trie, n.clone());
            assert!(!r.is_scalar(), "{n:?} is not in its part's tree");
            found += 1;
        }
    }
    assert!(found > 0);
    std::fs::remove_dir_all(&tmp).unwrap();
}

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
