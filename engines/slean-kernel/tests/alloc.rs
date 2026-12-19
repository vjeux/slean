//! spec 014 FR51: slean-kcheck's global allocator takes small blocks from slean-rt's heap and
//! large ones from the C library, with huge pages asked for on the largest.

use std::process::Command;

const MANY_FIELDS: &[u8] = include_bytes!("data/many-fields.ndjson.zst");

/// spec 014 FR51: a check by slean-kcheck, whose every allocation goes through its global
/// allocator (blocks of a few bytes, growing tables, sessions' arrays of megabytes), accepts the
/// export, on one thread and on four.
#[test]
fn a_check_through_the_global_allocator_accepts() {
    let text = zstd::decode_all(MANY_FIELDS).expect("decompress the export");
    let dir = std::env::temp_dir().join(format!("slean-alloc-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a temporary directory");
    let path = dir.join("many-fields.ndjson");
    std::fs::write(&path, text).expect("write the export");
    for threads in ["1", "4"] {
        let out = Command::new(env!("CARGO_BIN_EXE_slean-kcheck"))
            .arg("check")
            .arg(&path)
            .args(["-j", threads])
            .output()
            .expect("run slean-kcheck");
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(
            out.status.success() && stdout.starts_with("accepted"),
            "-j {threads}: {stdout}{}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
    let _ = std::fs::remove_dir_all(&dir);
}
