//! The value store (spec 017 FR40) against the reference toolchain's .olean files: every module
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

/// spec 017 FR40: Init.Data.SInt.Basic's closure, encoded as a value store (each distinct object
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

/// spec 003 FR14, spec 017 FR40: a truncated store, or one whose reference points past every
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

/// spec 017 FR40: a hydrated directory holds every module's files, byte for byte.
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

/// spec 017 FR39: a database built with its value store carries it, and packed, the store's
/// sections come back the same.
#[test]
fn a_compact_database_keeps_its_value_store() {
    use slean_db::{BuildOptions, Db, ProofsMode, build_with};
    let search = SearchPath::new(vec![lib_lean()]);
    let opts = BuildOptions {
        proofs: ProofsMode::Inline,
        block_size: 0,
        values: true,
    };
    let built = build_with(&search, &[mod_name("Init.Prelude")], opts).unwrap();
    let db = Db::from_vec(built.main).unwrap();
    assert!(slean_db::values::of_db(&db).unwrap().is_some());
    // Packed, the value store's sections come back the same, the references stored raw (coded
    // block by block already) and the other columns under zstd (spec 017 FR38).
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
        for id in [sec::VALUES_BODIES, sec::VALUES_LENS, sec::VALUES_MODULES] {
            assert_eq!(codec_of(id), codec::ZSTD, "section {id}");
        }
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
}

/// spec 017 FR40: a module's files are hydrated from a prefix of the store (the segments holding the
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

/// spec 017 FR42: a delta store holds what its base lacks. Init.Core's closure written against
/// Init.Prelude's store holds exactly the objects Init.Core's own store has beyond the base's, in
/// smaller columns; decoded over the base it gives back every module's files (the base's module
/// included), byte for byte. A delta refuses another base and a plain decoder, and a base that is
/// not the store of the closure's first modules is refused.
#[test]
fn a_delta_store_holds_what_its_base_lacks() {
    use slean_db::values::{Decoder, encode_delta, encode_segmented};
    let search = SearchPath::new(vec![lib_lean()]);
    let base_closure = open_closure(&search, &[mod_name("Init.Prelude")]).unwrap();
    let base = encode_segmented(&base_closure, 4096).unwrap();
    let full_closure = open_closure(&search, &[mod_name("Init.Core")]).unwrap();
    let full = encode_segmented(&full_closure, 4096).unwrap();
    let mut both = open_closure(&search, &[mod_name("Init.Prelude")]).unwrap();
    let base_len = both.len();
    both.extend(open_closure(&search, &[mod_name("Init.Core")]).unwrap());
    let delta = encode_delta(&base, base_len, &both, None, 4096).unwrap();
    let b = delta.base.expect("a delta store names its base");
    assert_eq!((b.id, b.count), (base.content_id_bytes(), base.count));
    // On its own in a file, with its base named.
    let file = slean_db::values::to_file(delta.clone()).unwrap();
    let back = slean_db::values::of_file(&file).unwrap().unwrap();
    assert_eq!(back.base, delta.base);
    assert_eq!(back.content_id_bytes(), delta.content_id_bytes());
    // Its objects: the full store's past the base's, and copies of the base's outside its shared
    // table that its modules reach (layout 4), a few.
    assert!(base.count + delta.count >= full.count);
    assert!((base.count + delta.count - full.count) * 20 < delta.count);
    let size = |e: &slean_db::values::Encoded| e.lens.len() + e.bodies.len() + e.refs.len();
    assert!(
        size(&delta) < size(&full),
        "{} vs {}",
        size(&delta),
        size(&full)
    );
    // Decoded over its base: every module of the closure, byte for byte.
    let dec = Decoder::with_base(&delta, decode(&base).unwrap(), base.content_id_bytes())
        .unwrap()
        .finish()
        .unwrap();
    assert_eq!(dec.len(), (base.count + delta.count) as usize);
    assert_eq!(dec.modules.len(), full_closure.len());
    let dir = std::env::temp_dir().join(format!("slean-delta-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    dec.hydrate(&dir).unwrap();
    let mut files = 0;
    for f in walk(&dir) {
        let rel = f.strip_prefix(&dir).unwrap();
        assert_eq!(
            std::fs::read(&f).unwrap(),
            std::fs::read(lib_lean().join(rel)).unwrap(),
            "{}",
            rel.display()
        );
        files += 1;
    }
    assert!(files >= 5 * full_closure.len(), "{files} files");
    std::fs::remove_dir_all(&dir).unwrap();
    // Another base, or no base, is refused.
    assert!(Decoder::with_base(&delta, decode(&base).unwrap(), [0; 16]).is_err());
    assert!(decode(&delta).is_err());
    // A base that is not the store of the closure's first modules is refused.
    let core = open_closure(&search, &[mod_name("Init.Core")]).unwrap();
    assert!(encode_delta(&base, core.len(), &core, None, 4096).is_err());
    assert!(encode_delta(&full, base_len, &both, None, 4096).is_err());
}

/// spec 017 FR40: the same closure gives the same store, byte for byte, whatever the threads did
/// (pass 1 runs per chain in parallel, the ids are given out in closure order): Init.Core's closure
/// encoded three times, the third on one thread, has one content id and the same columns, and its
/// file form is the same bytes (the CDN names objects and hydrated copies by them, spec 035).
#[test]
fn the_same_closure_gives_the_same_store() {
    let search = SearchPath::new(vec![lib_lean()]);
    let closure = open_closure(&search, &[mod_name("Init.Core")]).unwrap();
    let a = encode(&closure).unwrap();
    let b = encode(&closure).unwrap();
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(1)
        .build()
        .unwrap();
    let c = pool.install(|| encode(&closure).unwrap());
    for x in [&b, &c] {
        assert_eq!(x.content_id(), a.content_id());
        assert_eq!(
            (&x.lens, &x.bodies, &x.refs, &x.modules),
            (&a.lens, &a.bodies, &a.refs, &a.modules)
        );
    }
    let (fa, fc) = (
        slean_db::values::to_file(a).unwrap(),
        slean_db::values::to_file(c).unwrap(),
    );
    assert_eq!(fa, fc);
}

/// The files the written-file hook was called with (`a_hydrated_file_is_announced_once_in_place`).
static WRITTEN: std::sync::Mutex<Vec<PathBuf>> = std::sync::Mutex::new(Vec::new());

/// spec 017 FR41 (with spec 017 FR22): hydration announces each module file it writes, once the file
/// is in place under its own name, through `values::set_written_hook` (slean's driver records it as
/// validated there); every one of Init.Prelude's five files is announced, and exists when it is.
#[test]
fn a_hydrated_file_is_announced_once_in_place() {
    slean_db::values::set_written_hook(|p| {
        assert!(
            p.exists(),
            "{} announced before it is in place",
            p.display()
        );
        WRITTEN.lock().unwrap().push(p.to_path_buf());
    });
    let closure = open_closure(
        &SearchPath::new(vec![lib_lean()]),
        &[mod_name("Init.Prelude")],
    )
    .unwrap();
    let dec = decode(&encode(&closure).unwrap()).unwrap();
    let dir = std::env::temp_dir().join(format!("slean-hydrate-hook-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let n = dec.hydrate(&dir).unwrap();
    let seen: Vec<PathBuf> = WRITTEN
        .lock()
        .unwrap()
        .iter()
        .filter(|p| p.starts_with(&dir))
        .cloned()
        .collect();
    assert_eq!(seen.len(), n);
    for f in [
        "Init/Prelude.olean",
        "Init/Prelude.olean.server",
        "Init/Prelude.olean.private",
        "Init/Prelude.ir.sig",
        "Init/Prelude.ir",
    ] {
        assert!(seen.contains(&dir.join(f)), "{f}");
    }
    std::fs::remove_dir_all(&dir).unwrap();
}

/// Init.Prelude's part files (the bytes `lean` wrote), as `values::encode_parts` takes them.
fn prelude_parts() -> slean_db::values::PartsModule {
    let olean = lib_lean().join("Init/Prelude.olean");
    let parts = [
        ".olean",
        ".olean.server",
        ".olean.private",
        ".ir.sig",
        ".ir",
    ]
    .iter()
    .filter_map(|s| {
        let p = PathBuf::from(format!("{}{}", olean.with_extension("").display(), s));
        std::fs::read(&p).ok().map(|b| (s.to_string(), b))
    })
    .collect();
    slean_db::values::PartsModule {
        name: vec!["Init".into(), "Prelude".into()],
        path: olean,
        parts,
    }
}

/// spec 017 FR44: a module given as its part files' bytes (what `lean` writes) encodes to the same
/// store as its files on disk, and its store gives the files back byte for byte.
#[test]
fn a_module_given_as_bytes_encodes_like_its_files() {
    let closure = open_closure(
        &SearchPath::new(vec![lib_lean()]),
        &[mod_name("Init.Prelude")],
    )
    .unwrap();
    let from_files = encode(&closure).unwrap();
    let from_bytes = slean_db::values::encode_parts(vec![prelude_parts()]).unwrap();
    assert_eq!(from_bytes.content_id(), from_files.content_id());
    let dec = decode(&from_bytes).unwrap();
    for (suffix, bytes) in dec.module_files(0).unwrap() {
        let p = format!("{}{}", lib_lean().join("Init/Prelude").display(), suffix);
        assert!(bytes == std::fs::read(&p).unwrap(), "{p}");
    }
}

/// spec 017 FR44, FR45: a module's own `.slean` under the local profile stores every section raw,
/// packed (no page padding; read, not opened as a database), and round-trips; its module's content id (`ids_of_path`) is the module's own (`module_id`), the
/// same in a shipped file and in a store of many modules.
#[test]
fn a_local_slean_file_round_trips_with_its_modules_ids() {
    use slean_db::values::{Profile, ids_of_path, of_file, to_file_with};
    let dir = std::env::temp_dir().join(format!("slean-local-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let enc = slean_db::values::encode_parts(vec![prelude_parts()]).unwrap();
    let local = to_file_with(enc.clone(), Profile::Local).unwrap();
    let h = slean_db::format::parse_header(&local).unwrap();
    assert!(h.codecs.iter().all(|&c| c == slean_db::format::codec::RAW));
    // Packed: the header as long as its table, the sections after it with no padding.
    assert!(h.packed);
    let content: usize = h.sections.iter().map(|s| s.1.len()).sum();
    assert_eq!(local.len(), 100 + 24 * h.sections.len() + content);
    let back = decode(&of_file(&local).unwrap().unwrap()).unwrap();
    let orig = decode(&enc).unwrap();
    assert!(back.module_files(0).unwrap() == orig.module_files(0).unwrap());
    let (lp, dp) = (dir.join("Prelude.slean"), dir.join("Prelude.dist.slean"));
    std::fs::write(&lp, &local).unwrap();
    std::fs::write(&dp, slean_db::values::to_file(enc).unwrap()).unwrap();
    let (id, modules) = ids_of_path(&lp).unwrap().unwrap();
    assert_eq!(modules.len(), 1);
    assert_eq!(modules[0].0, "Init.Prelude");
    assert_eq!(ids_of_path(&dp).unwrap().unwrap(), (id, modules.clone()));
    // Read, never mapped as a database.
    assert!(slean_db::Db::open(&lp).is_err());
    // Init.Prelude inside Init.Core's closure store: the same module id.
    let closure =
        open_closure(&SearchPath::new(vec![lib_lean()]), &[mod_name("Init.Core")]).unwrap();
    let many = dir.join("core.slean");
    std::fs::write(
        &many,
        slean_db::values::to_file(encode(&closure).unwrap()).unwrap(),
    )
    .unwrap();
    let (_, all) = ids_of_path(&many).unwrap().unwrap();
    assert!(all.len() > 1);
    assert!(all.contains(&modules[0]));
    std::fs::remove_dir_all(&dir).unwrap();
}

/// spec 017 FR45: the delta store of modules given as their part files' bytes is the delta store
/// of their files (Init.Core's closure over the store of its first module).
#[test]
fn a_delta_of_parts_is_the_delta_of_their_files() {
    use slean_db::values::{SEGMENT, encode_delta, encode_parts_delta};
    let closure =
        open_closure(&SearchPath::new(vec![lib_lean()]), &[mod_name("Init.Core")]).unwrap();
    let base = encode(&closure[..1]).unwrap();
    let from_files = encode_delta(&base, 1, &closure, None, SEGMENT).unwrap();
    let parts = closure
        .iter()
        .map(|m| {
            let stem = m.path.with_extension("");
            slean_db::values::PartsModule {
                name: m.name.clone(),
                path: m.path.clone(),
                parts: [
                    ".olean",
                    ".olean.server",
                    ".olean.private",
                    ".ir.sig",
                    ".ir",
                ]
                .iter()
                .filter_map(|s| {
                    std::fs::read(format!("{}{s}", stem.display()))
                        .ok()
                        .map(|b| (s.to_string(), b))
                })
                .collect(),
            }
        })
        .collect();
    let from_parts = encode_parts_delta(&base, 1, parts, SEGMENT).unwrap();
    assert_eq!(from_parts.content_id(), from_files.content_id());
}

/// spec 017 FR48 tier 2: a module's `.slean` stores the proof-term cache entries its elaboration
/// stored (a section of its own, raw), found in place by key, one blob per key; the module's
/// content id does not depend on them.
#[test]
fn a_slean_file_stores_proof_term_cache_entries() {
    use slean_db::values::{
        Profile, ProofCache, encode_parts, ids_of_path, proof_cache_section, to_file_with,
    };
    let module = prelude_parts;
    let key = |i: u8| [i; 32];
    let entries = vec![
        (key(7), b"seven".to_vec()),
        (key(1), b"one".to_vec()),
        (key(7), b"seven again".to_vec()),
        (key(200), vec![0u8; 5000]),
    ];
    let dir = std::env::temp_dir().join(format!("slean-proof-cache-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let (with, without) = (dir.join("with.slean"), dir.join("without.slean"));
    let mut enc = encode_parts(vec![module()]).unwrap();
    enc.proof_cache = proof_cache_section(entries);
    std::fs::write(&with, to_file_with(enc, Profile::Local).unwrap()).unwrap();
    let plain = encode_parts(vec![module()]).unwrap();
    std::fs::write(&without, to_file_with(plain, Profile::Local).unwrap()).unwrap();
    let cache = ProofCache::of_path(&with).unwrap().unwrap();
    assert_eq!(cache.find(&key(1)), Some(&b"one"[..]));
    assert_eq!(cache.find(&key(7)), Some(&b"seven"[..]));
    assert_eq!(cache.find(&key(200)).map(<[u8]>::len), Some(5000));
    assert_eq!(cache.find(&key(3)), None);
    // Its keys, each once, in order (what an importer indexes them by).
    assert_eq!(
        cache.keys().collect::<Vec<_>>(),
        vec![key(1), key(7), key(200)]
    );
    assert!(ProofCache::of_path(&without).unwrap().is_none());
    assert_eq!(ids_of_path(&with).unwrap(), ids_of_path(&without).unwrap());
    std::fs::remove_dir_all(&dir).unwrap();
}

/// spec 017 FR45: a store records Lake's hash of each module's part files (what Lake's traces hold
/// for them, `computeBinFileHash`), read from its tables alone, so that Lake traces a module held
/// natively without decoding it; the hash is Lake's (checked against a `.hash` file Lake wrote,
/// where an oracle checkout has one).
#[test]
fn a_store_records_lakes_hashes_of_its_modules_parts() {
    use slean_db::values::{lake_hash, part_hashes_of_path};
    let closure =
        open_closure(&SearchPath::new(vec![lib_lean()]), &[mod_name("Init.Core")]).unwrap();
    let dir = std::env::temp_dir().join(format!("slean-part-hashes-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("store.slean");
    std::fs::write(
        &path,
        slean_db::values::to_file(encode(&closure).unwrap()).unwrap(),
    )
    .unwrap();
    let recorded = part_hashes_of_path(&path).unwrap().unwrap();
    assert_eq!(recorded.len(), closure.len());
    for (m, (name, parts)) in closure.iter().zip(&recorded) {
        assert_eq!(&m.name.join("."), name);
        let stem = m.path.with_extension("");
        let mut want = Vec::new();
        for s in [
            ".olean",
            ".olean.server",
            ".olean.private",
            ".ir.sig",
            ".ir",
        ] {
            if let Ok(b) = std::fs::read(format!("{}{s}", stem.display())) {
                want.push((s, lake_hash(&b)));
            }
        }
        assert_eq!(parts, &want, "{name}");
    }
    std::fs::remove_dir_all(&dir).unwrap();
    // Lake's own: a `.olean.hash` beside its `.olean` holds the hash in hex.
    let home = std::env::var_os("HOME")
        .map(PathBuf::from)
        .unwrap_or_default();
    let lib =
        home.join(".cache/slean-oracle/src/mathlib4/.lake/packages/batteries/.lake/build/lib/lean");
    let olean = lib.join("Batteries/Logic.olean");
    match (
        std::fs::read(&olean),
        std::fs::read_to_string(lib.join("Batteries/Logic.olean.hash")),
    ) {
        (Ok(b), Ok(h)) => assert_eq!(format!("{:016x}", lake_hash(&b)), h.trim()),
        _ => eprintln!(
            "note: no Lake-built {} here; Lake's own hash not compared",
            olean.display()
        ),
    }
}

/// spec 017 FR49: a shipped store keeps its module table raw (what every process importing from it
/// reads when it opens it, with nothing to decode), its lens and bodies under brotli.
#[test]
fn a_shipped_store_keeps_its_module_table_raw() {
    use slean_db::format::{codec, sec};
    let closure = open_closure(
        &SearchPath::new(vec![lib_lean()]),
        &[mod_name("Init.Prelude")],
    )
    .unwrap();
    let file = slean_db::values::to_file(encode(&closure).unwrap()).unwrap();
    let h = slean_db::format::parse_header(&file).unwrap();
    let codec_of = |id: u32| h.codecs[h.sections.iter().position(|s| s.0 == id).unwrap()];
    assert_eq!(codec_of(sec::VALUES_MODULES), codec::RAW);
    assert_eq!(codec_of(sec::VALUES_REFS), codec::RAW);
    assert_eq!(codec_of(sec::VALUES_LENS), codec::ZSTD);
    assert_eq!(codec_of(sec::VALUES_BODIES), codec::ZSTD);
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

/// spec 017 FR40 (layout 4): the objects several modules reach are numbered first (the shared
/// table), then each module's own, in a segment of its own modules: a module's files are built from
/// the shared table and the one segment holding its own objects, nothing else decoded, and they are
/// the files the whole store decodes to, byte for byte; a delta store's modules the same over their
/// base.
#[test]
fn a_module_needs_the_shared_table_and_its_own_segment() {
    use slean_db::values::{Lazy, encode_delta, encode_segmented};
    use std::sync::Arc;
    let search = SearchPath::new(vec![lib_lean()]);
    let closure = open_closure(&search, &[mod_name("Init.Core")]).unwrap();
    let enc = Arc::new(encode_segmented(&closure, 4096).unwrap());
    let whole = decode(&enc).unwrap();
    let lazy = Lazy::new(enc.clone(), None).unwrap();
    assert!(
        lazy.segments() > lazy.shared_segment_count() + 2,
        "own segments"
    );
    let mut own_seen = 0;
    for (i, m) in lazy.modules().iter().enumerate() {
        let fresh = Lazy::new(enc.clone(), None).unwrap();
        fresh.decode_shared().unwrap();
        let files = fresh.module_files(i).unwrap();
        assert_eq!(files, whole.module_files(i).unwrap(), "{}", m.name);
        let own = usize::from(fresh.own_segment(i).is_some());
        own_seen += own;
        assert_eq!(
            fresh.decoded_segments(),
            fresh.shared_segment_count() + own,
            "{}: decoded beyond the shared table and its own segment",
            m.name
        );
        // The same from the store decoded segment by segment across modules.
        assert_eq!(lazy.module_files(i).unwrap(), files);
    }
    assert!(own_seen > 0);
    // A delta store over Init.Prelude's store: its modules' files over the base, lazily.
    let base_closure = open_closure(&search, &[mod_name("Init.Prelude")]).unwrap();
    let base = Arc::new(encode_segmented(&base_closure, 4096).unwrap());
    let mut both = open_closure(&search, &[mod_name("Init.Prelude")]).unwrap();
    let base_len = both.len();
    both.extend(open_closure(&search, &[mod_name("Init.Core")]).unwrap());
    let delta = Arc::new(encode_delta(&base, base_len, &both, None, 4096).unwrap());
    let full = slean_db::values::Decoder::with_base(
        &delta,
        decode(&base).unwrap(),
        base.content_id_bytes(),
    )
    .unwrap()
    .finish()
    .unwrap();
    let base_lazy = Arc::new(Lazy::new(base, None).unwrap());
    let dl = Lazy::new(delta, Some(base_lazy.clone())).unwrap();
    dl.decode_shared().unwrap();
    // Its own modules read their base's shared table only (the base objects outside it that they
    // reach are copied into the delta); its base's modules read the base.
    let (own, of_base): (Vec<usize>, Vec<usize>) =
        (0..dl.modules().len()).partition(|&i| !dl.is_base_module(i));
    assert!(!own.is_empty());
    for i in own.into_iter().chain(of_base) {
        assert_eq!(
            dl.module_files(i).unwrap(),
            full.module_files(i).unwrap(),
            "delta {}",
            dl.modules()[i].name
        );
        if !dl.is_base_module(i) {
            assert!(
                base_lazy.decoded_segments() <= base_lazy.shared_segment_count(),
                "{} read its base's own segments",
                dl.modules()[i].name
            );
        }
    }
}

/// spec 017 FR40 (perf-db: v4.37's `.olean` files are version 4 regions, the data size before the
/// data and empty closure and library tables after it): a module whose parts are version 4
/// regions of Lean 4.37 is stored and its parts rebuilt byte for byte; a version 4 region of an
/// older Lean, or a version 2 one of 4.37, is refused.
#[test]
fn version_4_parts_round_trip() {
    use slean_olean::writer::Compactor;
    let closure = open_closure(
        &SearchPath::new(vec![lib_lean()]),
        &[mod_name("Init.Prelude")],
    )
    .unwrap();
    let dec = decode(&encode(&closure).unwrap()).unwrap();
    let m = &dec.modules[0];
    let ch = &m.chains[0];
    // Init.Prelude's data parts, written again as Lean 4.37 writes them.
    let as_version = |lean: &str, version: u8| -> Vec<(String, Vec<u8>)> {
        let mut c = Compactor::new(ch.base_addr);
        c.max_shared = true;
        ch.roots
            .iter()
            .zip(slean_db::values::DATA_SUFFIXES)
            .map(|(&r, s)| {
                let b = c
                    .write_part(&dec, r, lean, &ch.githash, ch.flags, version)
                    .unwrap();
                (s.to_string(), b)
            })
            .collect()
    };
    let module = |parts| slean_db::values::PartsModule {
        name: vec!["Init".into(), "Prelude".into()],
        path: lib_lean().join("Init/Prelude.olean"),
        parts,
    };
    let v4 = as_version("4.37.0", 4);
    assert_eq!(&v4[0].1[..1], b"o");
    let enc = slean_db::values::encode_parts(vec![module(v4.clone())]).unwrap();
    let back = decode(&enc).unwrap().module_files(0).unwrap();
    assert_eq!(back.len(), v4.len());
    for ((s, b), (t, c)) in back.iter().zip(&v4) {
        assert_eq!((s.to_string(), b), (t.clone(), c), "{s}");
    }
    // Through a shipped file too.
    let file = slean_db::values::to_file(enc).unwrap();
    let enc = slean_db::values::of_file(&file).unwrap().unwrap();
    assert_eq!(decode(&enc).unwrap().module_files(0).unwrap(), back);
    // A version 4 region of Lean 4.36, a version 2 region of Lean 4.37: refused.
    for (lean, version) in [("4.36.0", 4), ("4.37.0", 2)] {
        let err = slean_db::values::encode_parts(vec![module(as_version(lean, version))])
            .expect_err("refused")
            .to_string();
        assert!(
            err.contains(&format!("a version {version} region")),
            "{err}"
        );
    }
}

/// spec 003 FR18 (perf-sat's fuzzing): a shipped store whose scalar array declares a length its
/// body does not hold (505 TB of data for its segment) is refused, decoded segment by segment or
/// whole, rather than aborting on the allocation.
#[test]
fn a_store_declaring_sizes_it_does_not_hold_is_refused() {
    let mut bytes = std::fs::read(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/data/huge-scalar-array.slean"),
    )
    .unwrap();
    // Written at database format 6: its header brought to this build's, so that the decoder reads
    // it.
    bytes[8..12].copy_from_slice(&slean_db::format::VERSION.to_le_bytes());
    let enc = std::sync::Arc::new(slean_db::values::of_file(&bytes).unwrap().unwrap());
    if let Ok(lazy) = slean_db::values::Lazy::new(enc.clone(), None) {
        let lazy_failed = lazy.decode_shared().is_err()
            || (0..lazy.modules().len()).any(|i| lazy.module_files(i).is_err());
        assert!(lazy_failed, "decoded segment by segment");
    }
    assert!(decode(&enc).is_err(), "decoded whole");
}

/// spec 003 FR18 (perf-sat's fuzzing): a store whose count of objects is more than its lengths
/// column can hold (each object takes a byte of it at least) is refused when it is read, before
/// the decoder sizes anything from that count (a count of 3 billion asked for tens of GB).
#[test]
fn a_store_counting_more_objects_than_it_holds_is_refused() {
    let closure = open_closure(
        &SearchPath::new(vec![lib_lean()]),
        &[mod_name("Init.Prelude")],
    )
    .unwrap();
    let enc = encode(&closure).unwrap();
    // The module table (kept raw) starts with the count and the content id.
    let mut table = enc.count.to_le_bytes().to_vec();
    table.extend_from_slice(&enc.content_id_bytes());
    let mut file = slean_db::values::to_file(enc).unwrap();
    let at = file
        .windows(table.len())
        .position(|w| w == table)
        .expect("the module table");
    file[at..at + 4].copy_from_slice(&3_000_000_000u32.to_le_bytes());
    let err = slean_db::values::of_file(&file)
        .err()
        .expect("refused")
        .to_string();
    assert!(
        err.contains("more objects than its lengths column holds"),
        "{err}"
    );
}
