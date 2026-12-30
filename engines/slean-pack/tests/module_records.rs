//! What a module's own pack has beside its module: Lake's hashes of its official files (spec 017 FR50), so that a build's checks read them rather than make the files
//! again to hash them, and the proof-term cache entries that its elaboration stored (spec 017 FR48).

use slean_base::name;
use slean_base::part;
use slean_olean::image::{Image, Part};
use slean_olean::writer::{Child, Compactor, Node, ObjGraph};
use slean_pack::grown::{Hashes, Kept};
use slean_pack::raw::Pack;
use slean_pack::{adapter, held, lake_traces, records};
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

/// spec 017 FR45, FR50: Lake's traces go by the hashes of a module's official files, once a build has written them down in the module's own pack: of that pack, and not
/// of another one that somebody puts there. Until then they go by what the pack says itself. Where nobody believes what's written down, all of the pack is read, and the
/// hashes are worked out again; one that was changed is none. And what official Lake would write into a `.hash` file is that hash.
#[test]
fn a_module_s_official_files_have_official_hashes() {
    let (img, bytes) = image();
    let pack = adapter::module_pack(&name!("M").into(), &img, None, Vec::new()).unwrap();
    let dir = std::env::temp_dir().join(format!("slean-part-hashes-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let own = dir.join("M.slean");
    std::fs::write(&own, &pack).unwrap();
    let sums = held::part_sums_of(&own).expect("the module's pack");
    assert!(matches!(sums.0[..], [(part::Part::Olean, _)]), "{sums:?}");
    assert_eq!(sums.1, Pack::of_bytes(pack.clone()).unwrap().content_id);
    let files = adapter::module_files(&Pack::of_bytes(pack.clone()).unwrap()).unwrap();
    assert!(files.len() == 1 && files[0].1 == bytes);
    let hash = records::lake_hash(&bytes);
    let official = (vec![(part::Part::Olean, hash)], sums.1);
    assert_ne!(official, sums);
    let written = held::official_hashes(&own).unwrap();
    assert_eq!((written.each.clone(), written.of), official);
    let olean = dir.join("M.olean");
    assert_eq!(adapter::held_hash_file(&olean), None, "nobody's build");
    let of_another = Hashes {
        of: [7; 32],
        ..written.clone()
    };
    let another_s = Hashes {
        each: vec![(part::Part::Olean, 7)],
        ..written.clone()
    };
    let told = [
        (None, &sums, &sums),
        (Some(of_another), &sums, &sums),
        (
            Some(another_s.clone()),
            &(another_s.each, sums.1),
            &official,
        ),
        (Some(written), &official, &official),
    ];
    for (hashes, said, looked_at) in told {
        let kept = Kept {
            hashes,
            ..Kept::default()
        };
        lake_traces::fill_new(&own, &[], &[], &kept).unwrap();
        assert_eq!(held::part_hashes_of(&own).as_ref(), Some(said));
        assert_eq!(held::part_hashes_looked_at(&own).as_ref(), Ok(looked_at));
        assert_eq!(held::part_sums_of(&own).as_ref(), Some(&sums));
    }
    let trace = lake_traces::Record {
        data: b"{}".to_vec(),
        mtime: (1, 0),
    };
    let records = [("lib/lean/M.trace".to_string(), trace)].into();
    lake_traces::fill_pack(&own, &records).unwrap();
    assert_eq!(adapter::held_hash_file(&olean), Some((own.clone(), hash)));
    assert_eq!(adapter::held_hash_file(&dir.join("M.olean.private")), None);
    // (its last piece, with one byte that's another)
    let mut other = pack;
    *other.last_mut().unwrap() ^= 1;
    std::fs::write(&own, &other).unwrap();
    assert!(held::part_hashes_looked_at(&own).is_err());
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
    let section = records::section(entries);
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
