//! The value store (spec 018 FR12) against the reference toolchain's .olean files: every module
//! part re-compacted from the encoded store is its file, byte for byte.

use slean_db::values::{decode, encode};
use slean_olean::closure::{SearchPath, mod_name, open_closure};
use std::path::PathBuf;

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

/// spec 018 FR12: Init.Data.SInt.Basic's closure, encoded as a value store (each distinct object
/// once, its derivable fields left out, its references by recency) and decoded, re-compacts every
/// module's parts (its `.olean` chain and its `.ir` chain) to the bytes of their files (boxed scalars with the top bit set, such as
/// `Int64`'s bounds, included); the store is several times smaller than the files.
#[test]
fn value_store_unpacks_to_the_module_files() {
    let closure = open_closure(
        &SearchPath::new(vec![lib_lean()]),
        &[mod_name("Init.Data.SInt.Basic")],
    )
    .unwrap();
    let enc = encode(&closure).unwrap();
    let dec = decode(&enc).unwrap();
    assert_eq!(dec.modules.len(), closure.len());
    let (mut parts, mut file_bytes) = (0, 0);
    for (i, m) in closure.iter().enumerate() {
        assert_eq!(dec.modules[i].name, m.name.join("."));
        let files = dec.module_files(i).unwrap();
        // The data chain's parts, then the IR chain's two.
        assert_eq!(files.len(), m.image.parts().len() + 2);
        let stem = m.path.with_extension("");
        for (suffix, f) in files {
            let mut p = stem.clone().into_os_string();
            p.push(suffix);
            let want = std::fs::read(&p).unwrap();
            assert!(f == want, "{} differs", PathBuf::from(p).display());
            parts += 1;
            file_bytes += want.len();
        }
    }
    let stored = enc.lens.len() + enc.bodies.len() + enc.refs.len() + enc.modules.len();
    assert!(parts > 10, "{parts} parts");
    assert!(stored * 2 < file_bytes, "{stored} bytes for {file_bytes}");
}

/// spec 003 FR14, spec 018 FR12: a truncated store, or one whose reference points past every
/// object, is refused with an error.
#[test]
fn malformed_value_stores_are_refused() {
    let closure = open_closure(
        &SearchPath::new(vec![lib_lean()]),
        &[mod_name("Init.Prelude")],
    )
    .unwrap();
    let enc = encode(&closure).unwrap();
    let mut cut = enc.clone();
    cut.bodies.truncate(cut.bodies.len() / 2);
    assert!(decode(&cut).is_err());
    let mut cut = enc.clone();
    cut.refs.truncate(cut.refs.len() / 2);
    assert!(decode(&cut).is_err());
    // The first object reference made to point far back.
    let mut far = enc.clone();
    let i = far.refs.iter().position(|b| b & 1 == 0).unwrap();
    far.refs.splice(i..i + 1, [0xfe, 0xff, 0xff, 0x7f]);
    assert!(decode(&far).is_err());
}

/// spec 018 FR12: a hydrated directory holds every module's files, byte for byte.
#[test]
fn a_hydrated_directory_holds_the_module_files() {
    let closure = open_closure(
        &SearchPath::new(vec![lib_lean()]),
        &[mod_name("Init.Prelude")],
    )
    .unwrap();
    let dec = decode(&encode(&closure).unwrap()).unwrap();
    let dir = std::env::temp_dir().join(format!("slean-hydrate-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let n = dec.hydrate(&dir).unwrap();
    assert!(n >= 5, "{n} files");
    for f in [
        "Init/Prelude.olean",
        "Init/Prelude.olean.server",
        "Init/Prelude.olean.private",
        "Init/Prelude.ir.sig",
        "Init/Prelude.ir",
    ] {
        assert_eq!(
            std::fs::read(dir.join(f)).unwrap(),
            std::fs::read(lib_lean().join(f)).unwrap(),
            "{f}"
        );
    }
    std::fs::remove_dir_all(&dir).unwrap();
}

/// spec 018 FR13: a database built with its value store carries it, and its hydrated directory
/// holds every module's files, byte for byte; a second call finds the kept copy (a complete
/// directory is marked, and written under a temporary name first).
#[test]
fn a_database_hydrates_its_module_files() {
    use slean_db::{BuildOptions, Db, ProofsMode, build_with};
    let search = SearchPath::new(vec![lib_lean()]);
    let opts = BuildOptions {
        proofs: ProofsMode::Inline,
        block_size: 0,
        values: true,
    };
    let built = build_with(&search, &[mod_name("Init.Prelude")], opts).unwrap();
    let bytes = built.main.clone();
    let db = Db::from_vec(built.main).unwrap();
    let enc = slean_db::values::of_db(&db).unwrap().unwrap();
    // spec 018 FR11: packed, the value store's sections come back the same, the references
    // stored raw (range-coded already) and the other columns compressed.
    {
        use slean_db::format::{codec, sec};
        let c = slean_db::compact::pack(&db).unwrap();
        let h = slean_db::format::parse_header(&c).unwrap();
        let codec_of = |id: u32| {
            h.codecs[h
                .sections
                .iter()
                .position(|s| s.0 == id)
                .expect("a section")]
        };
        assert_eq!(codec_of(sec::VALUES_REFS), codec::RAW);
        assert_eq!(codec_of(sec::VALUES_BODIES), codec::ZSTD);
        let unpacked = Db::from_vec(c).unwrap();
        for id in [
            sec::VALUES_MODULES,
            sec::VALUES_LENS,
            sec::VALUES_BODIES,
            sec::VALUES_REFS,
        ] {
            assert_eq!(
                db.section_bytes(id),
                unpacked.section_bytes(id),
                "section {id}"
            );
        }
    }
    // Stored with its content id, which names its hydrated copy.
    assert_eq!(
        slean_db::values::stored_id(&db),
        Some(enc.content_id_bytes())
    );
    assert!(slean_db::values::hydrated_dir(&db).is_none_or(|d| d.ends_with(enc.content_id())));
    // A store whose columns no longer match its content id is refused.
    let (_, range) = db
        .sections()
        .iter()
        .find(|s| s.0 == slean_db::format::sec::VALUES_BODIES)
        .unwrap()
        .clone();
    let mut tampered = bytes;
    tampered[range.start + 100] ^= 0x40;
    let bad = Db::from_vec(tampered).unwrap();
    let scratch = std::env::temp_dir().join(format!("slean-hydrated-bad-{}", std::process::id()));
    assert!(slean_db::values::hydrate_into(&bad, &scratch).is_err());
    assert!(!scratch.exists());
    let cache = std::env::temp_dir().join(format!("slean-hydrated-cache-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&cache);
    let dir = cache.join("store");
    assert!(slean_db::values::hydrate_into(&db, &dir).unwrap());
    for f in ["Init/Prelude.olean", "Init/Prelude.ir"] {
        assert_eq!(
            std::fs::read(dir.join(f)).unwrap(),
            std::fs::read(lib_lean().join(f)).unwrap(),
            "{f}"
        );
    }
    let mtime = std::fs::metadata(dir.join("Init/Prelude.olean"))
        .unwrap()
        .modified()
        .unwrap();
    assert!(slean_db::values::hydrate_into(&db, &dir).unwrap());
    assert_eq!(
        std::fs::metadata(dir.join("Init/Prelude.olean"))
            .unwrap()
            .modified()
            .unwrap(),
        mtime,
        "the kept copy is reused"
    );
    std::fs::remove_dir_all(&cache).unwrap();
}

/// spec 018 FR13: a module's files are hydrated from a prefix of the store (the segments holding the
/// objects up to its bound, here of 4,096 objects, decoded in parallel): an early module of
/// Init.Core's closure decodes fewer objects than the store holds, and a later one continues from
/// there; each module's files are its files, and the whole store decodes the same in segments.
#[test]
fn a_module_hydrates_from_a_prefix_of_the_store() {
    let closure =
        open_closure(&SearchPath::new(vec![lib_lean()]), &[mod_name("Init.Core")]).unwrap();
    let enc = slean_db::values::encode_segmented(&closure, 4096).unwrap();
    let whole = decode(&enc).unwrap();
    assert_eq!(whole.len(), enc.count as usize);
    let mut dec = slean_db::values::Decoder::new(&enc).unwrap();
    let dir = std::env::temp_dir().join(format!("slean-lazy-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let first = dec.module("Init.Prelude").expect("in the store");
    let last = dec.module("Init.Core").expect("in the store");
    assert!(first < last);
    dec.hydrate_module(first, &dir).unwrap();
    let after_first = dec.decoded().len();
    assert!(
        after_first < enc.count as usize,
        "a prefix: {after_first} of {}",
        enc.count
    );
    dec.hydrate_module(last, &dir).unwrap();
    assert!(dec.decoded().len() >= after_first);
    for f in [
        "Init/Prelude.olean",
        "Init/Prelude.olean.server",
        "Init/Core.olean",
        "Init/Core.ir",
    ] {
        assert_eq!(
            std::fs::read(dir.join(f)).unwrap(),
            std::fs::read(lib_lean().join(f)).unwrap(),
            "{f}"
        );
    }
    // Nothing left under a temporary name.
    let tmp = walk(&dir)
        .into_iter()
        .filter(|p| p.to_string_lossy().contains(".tmp."))
        .count();
    assert_eq!(tmp, 0);
    std::fs::remove_dir_all(&dir).unwrap();
}

fn walk(d: &std::path::Path) -> Vec<PathBuf> {
    let mut out = Vec::new();
    for e in std::fs::read_dir(d).unwrap().flatten() {
        let p = e.path();
        if p.is_dir() {
            out.extend(walk(&p));
        } else {
            out.push(p);
        }
    }
    out
}
