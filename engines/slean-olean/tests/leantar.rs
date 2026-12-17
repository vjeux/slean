//! spec 004 FR26: slean's `leantar` (a port of leangz 0.1.20) writes and reads Lake's module
//! archives as stock Lean's `bin/leantar` does, byte for byte. The fixture is a module of the
//! Plausible project (`tests/module/Attr.*`, leangz's own test data; its trace's log and paths
//! dropped) and `Attr.ltar`, stock leantar 0.1.20's archive of it
//! (`leantar Attr.ltar Attr.trace Attr.olean Attr.olean.server Attr.olean.private`), with
//! `Attr.unpacked.trace`, the trace stock leantar unpacks from it.

use std::io::Cursor;
use std::path::{Path, PathBuf};

fn fixtures() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/module")
}

fn read(name: &str) -> Vec<u8> {
    std::fs::read(fixtures().join(name)).unwrap()
}

const PARTS: [&str; 3] = ["Attr.olean", "Attr.olean.server", "Attr.olean.private"];

/// spec 004 FR26: packing a module's trace and its three `.olean` parts gives stock leantar
/// 0.1.20's archive, byte for byte.
#[test]
fn a_module_packs_as_stock_leantar_packs_it() {
    let mut out = Vec::new();
    slean_olean::leantar::ltar::pack(
        &[fixtures()],
        &mut out,
        "Attr.trace",
        PARTS.map(String::from),
        true,
        false,
    )
    .unwrap();
    assert_eq!(out, read("Attr.ltar"));
}

/// spec 004 FR26: stock leantar's archive unpacks to the module's files as stock leantar unpacks
/// it: the `.olean` parts byte for byte, and the trace it rebuilds from the archive.
#[test]
fn a_stock_archive_unpacks_as_stock_leantar_unpacks_it() {
    let dir = std::env::temp_dir().join(format!("slean-leantar-test-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    slean_olean::leantar::ltar::unpack(
        std::slice::from_ref(&dir),
        Cursor::new(read("Attr.ltar")),
        false,
        None,
        false,
    )
    .unwrap_or_else(|e| panic!("{e}"));
    for part in PARTS {
        assert_eq!(std::fs::read(dir.join(part)).unwrap(), read(part), "{part}");
    }
    assert_eq!(
        std::fs::read(dir.join("Attr.trace")).unwrap(),
        read("Attr.unpacked.trace")
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 004 FR26: the object-graph compression of a module's three parts decompresses to them.
#[test]
fn a_module_s_parts_compress_and_decompress_to_themselves() {
    let parts: Vec<Vec<u8>> = PARTS.iter().map(|p| read(p)).collect();
    let refs: Vec<&[u8]> = parts.iter().map(|p| &p[..]).collect();
    let mut compressed = Vec::new();
    slean_olean::leantar::lgz::compress(&refs, &mut compressed);
    assert!(compressed.len() < parts.iter().map(Vec::len).sum::<usize>() / 2);
    let (buf, ranges) = slean_olean::leantar::lgz::decompress(Cursor::new(&compressed), 3);
    for (part, range) in parts.iter().zip(ranges) {
        assert_eq!(&buf[range], &part[..]);
    }
}
