//! spec 017 FR50: a module pack records Lake's hashes of its part files, so that a build's checks
//! read them rather than make the files again from the pack to hash them.

use slean_olean::image::{Image, Part};
use slean_olean::writer::{Child, Compactor, Node, ObjGraph};
use slean_pack::adapter;
use slean_pack::raw::Pack;
use std::path::PathBuf;
use std::sync::Arc;

/// A module file's objects: one `ModuleData` (Lean v4.36: imports, constNames, constants,
/// extraConstNames, entries, then `isModule`), every array empty.
struct Empty;

impl ObjGraph for Empty {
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

fn image() -> (Image, Vec<u8>) {
    let bytes = Compactor::new(0x1000_0000)
        .write_part(
            &Empty,
            Child::Obj(0),
            "4.36.0",
            &"0".repeat(40),
            slean_olean::header::FLAG_GMP,
            2,
        )
        .unwrap();
    let img = Image::from_parts(vec![
        Part::from_vec(PathBuf::from("M.olean"), bytes.clone()).unwrap(),
    ])
    .unwrap();
    (img, bytes)
}

/// spec 017 FR50: the part hashes a module pack records are what Lake computes of the part files
/// the pack gives back, and `native::part_hashes` reads them for a module's own `.slean`; a pack
/// written without them (before they were recorded) reads none, which leaves the caller to hash
/// the decoded files.
#[test]
fn a_module_packs_part_hashes_are_lakes_of_its_files() {
    let (img, bytes) = image();
    let record = slean_db::values::part_hashes_record(&[(".olean".to_string(), bytes.clone())]);
    let pack =
        adapter::module_pack("M", &img, None, vec![adapter::part_hashes_section(record)]).unwrap();
    let dir = std::env::temp_dir().join(format!("slean-part-hashes-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let own = dir.join("M.slean");
    std::fs::write(&own, &pack).unwrap();
    let recorded = slean_db::native::part_hashes(&slean_db::native::Held::Own(own.clone()), "M")
        .expect("the module pack's part hashes");
    let p = Pack::open(Arc::new(pack)).unwrap();
    let files = adapter::module_files(&p).unwrap();
    assert_eq!(files.len(), 1);
    assert_eq!(
        recorded,
        vec![(".olean", slean_db::values::lake_hash(&files[0].1))]
    );
    assert_eq!(
        recorded,
        vec![(".olean", slean_db::values::lake_hash(&bytes))]
    );
    // Positive control: without the section, nothing is recorded.
    let bare = adapter::module_pack("M", &img, None, Vec::new()).unwrap();
    std::fs::write(&own, &bare).unwrap();
    assert!(slean_db::native::part_hashes(&slean_db::native::Held::Own(own), "M").is_none());
    let _ = std::fs::remove_dir_all(&dir);
}
