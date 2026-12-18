//! slean_lean::env::pack_read: a module pack's parts built as Lean objects (spec 017 FR54).

use lean_types::OptionApi as _;
use lean_types::ProdApi as _;
use lean_types::lean::environment::ModuleDataApi as _;
use std::path::PathBuf;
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
    let parts = slean_lean::env::pack_read::read_parts(
        &own,
        &tmp.join("Init").join("Coe"),
        false,
        usize::MAX,
    )
    .unwrap();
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
