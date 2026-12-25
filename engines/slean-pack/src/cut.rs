//! spec 017 FR71: a pack written before slean checked the numbers it stores, one of whose tables
//! was too long for them, so that they were cut to their low 32 bits: it is refused. The files are
//! as long as such tables, but sparse: they take a few kilobytes of disk. (So they're opened as [`Pack::open`] does it: what a
//! file opens as reads all of it first, spec 017 FR74.)

use crate::format::{Codec, Profile, SectionKind};
use crate::raw::{Error, Pack};
use crate::tables::Most;
use crate::terms::TermTables;
use crate::write;
use slean_term::Store;
use std::os::unix::fs::FileExt;
use std::path::Path;

/// A table: its kind, its rows, its first bytes, and its length (zeros follow them).
type Table = (SectionKind, u64, Vec<u8>, u64);

/// The pack of `tables` written at `path`, opened there.
fn pack(path: &Path, tables: &[Table]) -> Pack {
    let lens: Vec<usize> = tables.iter().map(|t| t.3 as usize).collect();
    let (offsets, len) = write::layout(&lens);
    let entries: Vec<write::Entry> = tables
        .iter()
        .map(|t| write::Entry {
            kind: t.0,
            level: 0,
            codec: Codec::Raw,
            rows: t.1,
            logical: t.3,
            stored: t.3,
            id: [0; 16],
        })
        .collect();
    let head = write::head(
        Profile::Module as u8,
        Codec::Raw,
        &[0; 32],
        &[0; 32],
        &entries,
        &offsets,
    );
    let f = std::fs::File::create(path).unwrap();
    f.write_all_at(&head, 0).unwrap();
    for (t, &off) in tables.iter().zip(&offsets) {
        f.write_all_at(&t.2, off as u64).unwrap();
    }
    f.set_len(len as u64).unwrap();
    let map = slean_olean::archive::map_readonly(path).unwrap();
    Pack::open(std::sync::Arc::new(map)).unwrap()
}

/// What reading each table of `p` a reader opens first gives.
fn read(p: &Pack) -> Result<(), Error> {
    TermTables::of(p)?;
    p.lists()?;
    p.values()?;
    Ok(())
}

#[test]
fn a_table_cut_to_32_bits_is_refused() {
    use SectionKind::*;
    let words = |w: &[u32]| -> Vec<u8> { w.iter().flat_map(|x| x.to_le_bytes()).collect() };
    // An empty pack's tables.
    let store = Store::new().freeze();
    let empty = crate::terms::sections(&store, store.counts(), &Most::PACK).unwrap();
    let mut tables: Vec<Table> = empty
        .into_iter()
        .map(|s| (s.kind, s.rows, s.bytes.clone(), s.bytes.len() as u64))
        .collect();
    // A value of no reference and no scalar byte.
    let value = vec![0; 12];
    tables.extend([
        (List, 0, words(&[0]), 4),
        (Value, 1, value, 12),
        (ValueRefs, 0, vec![], 0),
        (ValueScalars, 0, vec![], 0),
    ]);
    let dir = std::env::temp_dir().join(format!("slean-pack-cut-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("cut.slean");
    assert_eq!(read(&pack(&path, &tables)), Ok(()));
    for (kind, unit) in [
        (Str, 1),
        (Levels, 1),
        (Nat, 1),
        (MData, 1),
        (Syntax, 1),
        (List, 4),
        (ValueRefs, 4),
        (ValueScalars, 1),
    ] {
        // Its data is 8 long, or 8 and 2^32 more, which 32 bits say as 8.
        for more in [0, 1 << 32] {
            let mut t = tables.clone();
            let at = t.iter().position(|t| t.0 == kind).unwrap();
            t[at] = match kind {
                ValueRefs => (kind, more + 8, vec![], (more + 8) * unit),
                ValueScalars => (kind, more + 8, vec![], more + 8),
                _ => (kind, 1, words(&[0, 8]), 8 + (more + 8) * unit),
            };
            let got = read(&pack(&path, &t));
            let cut = Err(Error::Cut { table: kind });
            assert_eq!(got, if more == 0 { Ok(()) } else { cut }, "{kind:?}");
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
}
