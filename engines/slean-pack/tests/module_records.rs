//! The records a module pack keeps beside its module: Lake's hashes of its part files (spec 017
//! FR50), so that a build's checks read them rather than make the files again from the pack to
//! hash them, and the proof-term cache entries its elaboration stored (spec 017 FR48).

use slean_base::name;
use slean_olean::image::{Image, Part};
use slean_olean::writer::{Child, Compactor, Node, ObjGraph};
use slean_pack::held::{self, Held};
use slean_pack::raw::Pack;
use slean_pack::{adapter, records};
use std::path::PathBuf;

/// A module file's objects: one `ModuleData` (Lean v4.36: imports, constNames, constants,
/// extraConstNames, entries, then `isModule`), every array empty.
struct Empty;

impl ObjGraph for Empty {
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
            // `some` of a node without a name and without children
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

fn image() -> (Image, Vec<u8>) {
    let bytes = Compactor::new(0x1000_0000)
        .write_part(
            &Empty,
            Child::Obj(0),
            slean_base::lean_release::VERSION,
            slean_base::lean_release::GITHASH,
            slean_olean::header::FLAG_GMP,
            4,
        )
        .unwrap();
    let img = Image::from_parts(vec![
        Part::from_vec(PathBuf::from("M.olean"), bytes.clone()).unwrap(),
    ])
    .unwrap();
    (img, bytes)
}

/// spec 017 FR50: the part hashes a module pack records are what Lake computes of the part files
/// the pack gives back, and `held::part_hashes` reads them for a module's own `.slean`; a pack
/// written without them (before they were recorded) reads none, which leaves the caller to hash
/// the decoded files.
#[test]
fn a_module_packs_part_hashes_are_lakes_of_its_files() {
    let (img, bytes) = image();
    let record = records::part_hashes_record(&[(slean_base::part::Part::Olean, bytes.clone())]);
    let pack = adapter::module_pack(
        &name!("M").into(),
        &img,
        None,
        vec![adapter::part_hashes_section(record)],
    )
    .unwrap();
    let dir = std::env::temp_dir().join(format!("slean-part-hashes-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let own = dir.join("M.slean");
    std::fs::write(&own, &pack).unwrap();
    let recorded =
        held::part_hashes(&Held::Own(own.clone())).expect("the module pack's part hashes");
    let p = Pack::of_bytes(pack).unwrap();
    let files = adapter::module_files(&p).unwrap();
    assert_eq!(files.len(), 1);
    assert_eq!(
        recorded,
        vec![(
            slean_base::part::Part::Olean,
            records::lake_hash(&files[0].1)
        )]
    );
    assert_eq!(
        recorded,
        vec![(slean_base::part::Part::Olean, records::lake_hash(&bytes))]
    );
    // Positive control: without the section, nothing is recorded.
    let bare = adapter::module_pack(&name!("M").into(), &img, None, Vec::new()).unwrap();
    std::fs::write(&own, &bare).unwrap();
    assert!(held::part_hashes(&Held::Own(own)).is_none());
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 017 FR48 tier 2: a module pack stores the proof-term cache entries its elaboration stored
/// (a section of its own, raw), found in place by key, one blob per key (the first given).
#[test]
fn a_module_pack_stores_proof_term_cache_entries() {
    let (img, _) = image();
    let key = |i: u8| [i; 32];
    let entries = vec![
        (key(7), b"seven".to_vec()),
        (key(1), b"one".to_vec()),
        (key(7), b"seven again".to_vec()),
        (key(200), vec![0u8; 5000]),
    ];
    let dir = std::env::temp_dir().join(format!("slean-pack-proof-cache-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let (with, without) = (dir.join("with.slean"), dir.join("without.slean"));
    let section = adapter::proof_cache_section(records::proof_cache_record(entries));
    let packed = adapter::module_pack(&name!("M").into(), &img, None, vec![section]).unwrap();
    let plain = adapter::module_pack(&name!("M").into(), &img, None, Vec::new()).unwrap();
    std::fs::write(&with, &packed).unwrap();
    std::fs::write(&without, &plain).unwrap();
    let cache = records::ProofCache::of_path(&with).expect("its proof-term cache");
    assert_eq!(cache.find(&key(1)), Some(&b"one"[..]));
    assert_eq!(cache.find(&key(7)), Some(&b"seven"[..]));
    assert_eq!(cache.find(&key(200)).map(<[u8]>::len), Some(5000));
    assert_eq!(cache.find(&key(3)), None);
    // Its keys, each once, in order (what an importer indexes them by).
    assert_eq!(
        cache.keys().collect::<Vec<_>>(),
        vec![key(1), key(7), key(200)]
    );
    // Positive control: a pack written without the section stores none.
    assert!(records::ProofCache::of_path(&without).is_none());
    let _ = std::fs::remove_dir_all(&dir);
}
