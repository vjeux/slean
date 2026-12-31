//! spec 004 FR26: slean's `leantar` (a port of leangz v0.1.22-pre2) writes and reads Lake's module
//! archives as stock Lean's `bin/leantar` does, byte for byte: stock leantar 0.1.21 (leangz
//! v0.1.22-pre2, Lean v4.37.0's) and 0.1.20 (Lean v4.33.1 to v4.36.0's, whose archive formats
//! 0.1.21's extend). The fixtures (`tests/module`):
//!
//! - `Attr.*`, a module of the Plausible project (leangz's own test data; its trace's log and paths
//!   dropped) in the version 2 `.olean` format, and `Attr.ltar`, stock leantar 0.1.20's archive of
//!   it (`leantar Attr.ltar Attr.trace Attr.olean Attr.olean.server Attr.olean.private`), with
//!   `Attr.unpacked.trace`, the trace stock leantar unpacks from it.
//! - `ExprHash.olean`, `ExprHash.olean.server` and `ExprHash.olean.private`, leangz
//!   v0.1.22-pre2's test module in the version 4 `.olean` format of Lean v4.37 (built by a Lean
//!   4.37.0 prerelease from a module that uses every `Expr` constructor whose cached hash changed in
//!   leanprover/lean4#16107, a dependent and a non-dependent `let` among them). `ExprHash.trace` is
//!   a trace as Lake v4.37.0 writes one, `ExprHash.ltar` stock leantar 0.1.21's archive of the
//!   module as Lake v4.37.0's `Module.packLtar` packs one (`leantar -s ExprHash.ltar ExprHash.trace
//!   -i 0 ExprHash.olean -i 0 ExprHash.olean.server -i 0 ExprHash.olean.private`), and
//!   `ExprHash.unpacked.trace` the trace stock leantar unpacks from it with [`EXPR_HASH_HASH`], as
//!   Lake's `Module.unpackLtar` unpacks one. `ExprHash.closures.ltar` is stock's archive, packed
//!   alike, of the module with a closure recorded in its `.olean` ([`with_closure`]), which no
//!   leantar compresses with `lgz`.
//! - `ScalarArray.olean` (built by Lean 4.34.1, its environment extension holding a `ByteArray`)
//!   and `WideScalarArray.olean` (built by Lean 4.34.0, holding `FloatArray`s of one and three
//!   elements), leangz v0.1.22-pre2's test data. `Arrays.ltar` is stock leantar 0.1.21's archive of
//!   both (`leantar Arrays.ltar Arrays.trace ScalarArray.olean WideScalarArray.olean`), and
//!   `Arrays.unpacked.trace` the trace stock leantar unpacks from it.
//!
//! The tests whose documentation names a test of leangz port leangz's `tests/module_compression.rs`
//! and `tests/ltar_fallback.rs` (`tests/leantar_string_nul.rs` ports its `tests/string_nul.rs`).

use std::io::Cursor;
use std::path::{Path, PathBuf};

fn fixtures() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/module")
}

fn read(name: &str) -> Vec<u8> {
    std::fs::read(fixtures().join(name)).unwrap()
}

/// A new empty directory for one test.
fn temp_dir(name: &str) -> PathBuf {
    let dir =
        std::env::temp_dir().join(format!("slean-leantar-test-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn pack(dir: &Path, trace: &str, args: &[&str], include_hash: bool) -> Vec<u8> {
    let mut out = Vec::new();
    slean_olean::leantar::ltar::pack(
        &[dir.to_path_buf()],
        &mut out,
        trace,
        args.iter().map(|a| a.to_string()),
        include_hash,
        false,
    )
    .unwrap();
    out
}

/// Unpacks `ltar` into a new directory `name`, which it returns.
fn unpack(name: &str, ltar: Vec<u8>, hash: Option<u64>) -> PathBuf {
    let dir = temp_dir(name);
    slean_olean::leantar::ltar::unpack(
        std::slice::from_ref(&dir),
        Cursor::new(ltar),
        false,
        hash,
        false,
    )
    .unwrap_or_else(|e| panic!("{e}"));
    dir
}

const PARTS: [&str; 3] = ["Attr.olean", "Attr.olean.server", "Attr.olean.private"];

/// spec 004 FR26: packing a module's trace and its three `.olean` parts gives stock leantar
/// 0.1.20's archive, byte for byte.
#[test]
fn a_module_packs_as_stock_leantar_packs_it() {
    let out = pack(&fixtures(), "Attr.trace", &PARTS, true);
    assert_eq!(out, read("Attr.ltar"));
}

/// spec 004 FR26: stock leantar's archive unpacks to the module's files as stock leantar unpacks
/// it: the `.olean` parts byte for byte, and the trace it rebuilds from the archive.
#[test]
fn a_stock_archive_unpacks_as_stock_leantar_unpacks_it() {
    let dir = unpack("attr", read("Attr.ltar"), None);
    for part in PARTS {
        assert_eq!(std::fs::read(dir.join(part)).unwrap(), read(part), "{part}");
    }
    assert_eq!(
        std::fs::read(dir.join("Attr.trace")).unwrap(),
        read("Attr.unpacked.trace")
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 004 FR26: a trace that says of its outputs what `leantar` doesn't know is unpacked as stock `leantar` unpacks it, the keys of each
/// object in its order; with a hash given for one that was packed without, too. And each file is for its user alone, as
/// stock's. Stock `leantar` is asked.
#[test]
fn a_trace_of_other_outputs_unpacks_as_stock_leantar_unpacks_it() {
    let Some(stock) = slean_test_env::stock_lean() else {
        return;
    };
    let dir = std::env::temp_dir().join(format!("slean-leantar-other-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let trace = r#"{"schemaVersion":"2025-09-10","outputs":{"zz":{"y":1,"x":[{"b":2,"a":3}]},"aa":["b","a"]},"depHash":"00000000000000aa","log":[],"inputs":[["b","2"]]}"#;
    std::fs::write(dir.join("M.trace"), trace).unwrap();
    std::fs::write(dir.join("M.olean"), "none").unwrap();
    let leantar = |args: &[&str], input: &str| {
        let mut run = std::process::Command::new(stock.join("bin/leantar"));
        run.args(args).current_dir(&dir);
        run.stdin(std::process::Stdio::piped());
        run.stderr(std::process::Stdio::null());
        let mut run = run.spawn().unwrap();
        let mut stdin = run.stdin.take().unwrap();
        std::io::Write::write_all(&mut stdin, input.as_bytes()).unwrap();
        drop(stdin);
        assert!(run.wait().unwrap().success(), "stock leantar {args:?}");
    };
    for (name, strip, hash) in [("whole", false, None), ("stripped", true, Some(0xab_u64))] {
        let mut args = vec!["M.ltar", "M.trace", "M.olean"];
        if strip {
            args.insert(0, "-s");
        }
        leantar(&args, "");
        let archive = std::fs::read(dir.join("M.ltar")).unwrap();
        let mut ours = Vec::new();
        let dirs = std::slice::from_ref(&dir);
        let files = [String::from("M.olean")];
        slean_olean::leantar::ltar::pack(dirs, &mut ours, "M.trace", files, !strip, false).unwrap();
        assert_eq!(ours, archive, "{name}: the archive");
        let [of_stock, of_ours] = ["stock", "ours"].map(|who| dir.join(format!("{name}-{who}")));
        for to in [&of_stock, &of_ours] {
            std::fs::create_dir_all(to).unwrap();
        }
        // (a path on Windows has `\\`)
        let mut one = serde_json::json!({"file": "M.ltar", "base": of_stock.to_str().unwrap()});
        if let Some(h) = hash {
            one["hash"] = format!("{h:016x}").into();
        }
        leantar(&["-x", "-f", "-j", "-"], &format!("[{one}]"));
        let to = std::slice::from_ref(&of_ours);
        slean_olean::leantar::ltar::unpack(to, Cursor::new(archive), true, hash, false)
            .unwrap_or_else(|e| panic!("{e}"));
        for file in ["M.trace", "M.olean"] {
            let [stock, ours] =
                [&of_stock, &of_ours].map(|d| std::fs::read_to_string(d.join(file)).unwrap());
            assert_eq!(ours, stock, "{name}: {file}");
            #[cfg(unix)]
            {
                use std::os::unix::fs::PermissionsExt as _;
                let mode = |d: &PathBuf| d.join(file).metadata().unwrap().permissions().mode();
                assert_eq!(mode(&of_ours), mode(&of_stock), "{name}: {file}");
            }
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 031 FR132: the trace of a module that a slean built says which, and says so after the archive too, packed
/// without the hash of what it was built from and unpacked with one, as Lake does; stock Lean's stays without.
#[test]
fn an_archive_keeps_the_number_of_the_slean_that_built_its_module() {
    let dir = std::env::temp_dir().join(format!("slean-leantar-number-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let (stock, ours) = (
        "{\"schemaVersion\": \"2025-09-10\", \"depHash\": \"01\"}",
        "\"slean\": \"3f\"",
    );
    for (trace, says) in [
        (stock.to_string(), None),
        (stock.replacen('{', &format!("{{{ours}, "), 1), Some("3f")),
    ] {
        std::fs::write(dir.join("M.trace"), trace).unwrap();
        let mut archive = Vec::new();
        let dirs = std::slice::from_ref(&dir);
        slean_olean::leantar::ltar::pack(dirs, &mut archive, "M.trace", [], false, false).unwrap();
        std::fs::remove_file(dir.join("M.trace")).unwrap();
        slean_olean::leantar::ltar::unpack(dirs, Cursor::new(archive), false, Some(0xab), false)
            .unwrap_or_else(|e| panic!("{e}"));
        let text = std::fs::read_to_string(dir.join("M.trace")).unwrap();
        let got: serde_json::Value = serde_json::from_str(&text).unwrap();
        assert_eq!(got["depHash"], "00000000000000ab");
        assert_eq!(got.get("slean").and_then(|v| v.as_str()), says, "{text}");
    }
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

/// Compresses `oleans` together, checks that they decompress to themselves, and returns the lgz
/// stream.
fn lgz_roundtrip(oleans: &[&[u8]]) -> Vec<u8> {
    let mut compressed = Vec::new();
    slean_olean::leantar::lgz::compress(oleans, &mut compressed);
    let (buf, ranges) =
        slean_olean::leantar::lgz::decompress(Cursor::new(&compressed), oleans.len());
    assert_eq!(ranges.len(), oleans.len());
    for (olean, range) in oleans.iter().zip(ranges) {
        assert!(
            &buf[range] == *olean,
            "a file does not decompress to itself"
        );
    }
    compressed
}

/// spec 004 FR26 (leangz's `test_single_olean_roundtrip`): one `.olean` compresses and
/// decompresses to itself.
#[test]
fn a_single_olean_compresses_and_decompresses_to_itself() {
    lgz_roundtrip(&[&read("Attr.olean")]);
}

/// spec 004 FR26 (leangz's `test_scalar_array_roundtrip`, ff38677): `ScalarArray.olean` holds a
/// `ByteArray`, a scalar array object whose header records element size 1, which unpacks with that
/// element size.
#[test]
fn a_byte_array_compresses_and_decompresses_to_itself() {
    lgz_roundtrip(&[&read("ScalarArray.olean")]);
}

/// spec 004 FR26 (leangz's `test_wide_scalar_array_roundtrip`, ff38677): `WideScalarArray.olean`
/// holds `FloatArray`s of one and three elements, scalar array objects whose headers record element
/// size 8, which the `SCALAR_ARRAY` opcode records.
#[test]
fn a_float_array_compresses_and_decompresses_to_itself() {
    lgz_roundtrip(&[&read("WideScalarArray.olean")]);
}

const EXPR_HASH: [&str; 3] = [
    "ExprHash.olean",
    "ExprHash.olean.server",
    "ExprHash.olean.private",
];

/// spec 004 FR26 (leangz's `test_v4_module_roundtrip`, 9b0aaf1): `ExprHash` was built with a Lean
/// version that writes version 4 `.olean`s, whose compacted data is framed by its size and a
/// closure section, and whose `Expr` hashes changed in leanprover/lean4#16107: its three parts
/// compress together (as `LGZ3`) and decompress to themselves, with the `Expr` data recomputed.
#[test]
fn a_v4_module_compresses_with_its_expr_hashes_recomputed() {
    let parts = EXPR_HASH.map(read);
    for part in &parts {
        assert_eq!(part[5], 4, "expected a version 4 .olean");
        assert!(slean_olean::leantar::lgz::is_supported(part));
    }
    let compressed = lgz_roundtrip(&[&parts[0], &parts[1], &parts[2]]);
    assert_eq!(&compressed[..4], b"LGZ3");
    // `Expr` data that `lgz` fails to recompute is stored verbatim, which still round-trips but
    // roughly doubles the size for this module.
    let input_size: usize = parts.iter().map(Vec::len).sum();
    assert!(
        compressed.len() * 100 < input_size * 20,
        "compressed to {} of {input_size} bytes; are the `Expr` hashes recomputed correctly?",
        compressed.len()
    );
}

/// `olean`, a version 4 `.olean` without closures, with its closure section claiming one closure
/// offset (`num_closure_offsets = 1`).
fn with_closure(mut olean: Vec<u8>) -> Vec<u8> {
    let len = olean.len();
    olean[len - 8] = 1;
    olean
}

/// spec 004 FR26 (leangz's `test_v4_closures_unsupported`, 9b0aaf1): a version 4 `.olean` with
/// closures records them after the compacted data, which `lgz` does not support.
#[test]
fn a_v4_olean_with_closures_is_not_supported() {
    let olean = with_closure(read("ExprHash.olean"));
    assert!(!slean_olean::leantar::lgz::is_supported(&olean));
}

/// Writes the `ExprHash` module (`olean` as its `.olean`) and its trace into a new directory `name`.
fn expr_hash_module(name: &str, olean: &[u8]) -> PathBuf {
    let dir = temp_dir(name);
    std::fs::write(dir.join(EXPR_HASH[0]), olean).unwrap();
    for part in &EXPR_HASH[1..] {
        std::fs::write(dir.join(part), read(part)).unwrap();
    }
    std::fs::write(dir.join("ExprHash.trace"), read("ExprHash.trace")).unwrap();
    dir
}

/// Packs the `ExprHash` module, `olean` as its `.olean`, with the plain trace `0`, as leangz's
/// `tests/ltar_fallback.rs` does, unpacks it, and checks that its files unpack to themselves.
fn ltar_roundtrip(name: &str, olean: &[u8]) {
    let src = expr_hash_module(name, olean);
    std::fs::write(src.join("ExprHash.trace"), "0").unwrap();
    let ltar = pack(&src, "ExprHash.trace", &EXPR_HASH, true);
    let dst = unpack(&format!("{name}-dst"), ltar, None);
    for file in EXPR_HASH {
        assert!(
            std::fs::read(src.join(file)).unwrap() == std::fs::read(dst.join(file)).unwrap(),
            "{file} does not match after pack/unpack"
        );
    }
    let _ = std::fs::remove_dir_all(&src);
    let _ = std::fs::remove_dir_all(&dst);
}

/// spec 004 FR26 (leangz's `test_supported_module_roundtrip`, 9b0aaf1): a version 4 module packs
/// and unpacks to itself.
#[test]
fn a_v4_module_packs_and_unpacks_to_itself() {
    ltar_roundtrip("v4", &read(EXPR_HASH[0]))
}

/// spec 004 FR26 (leangz's `test_closures_module_roundtrip`, 9b0aaf1): the closure section of a
/// version 4 `.olean` with closures is not empty. Here it claims one closure offset; `lgz` must not
/// be used for it, or for the other files of the module, which pack and unpack to themselves.
#[test]
fn a_module_with_closures_packs_without_lgz_and_unpacks_to_itself() {
    let olean = with_closure(read(EXPR_HASH[0]));
    assert!(!slean_olean::leantar::lgz::is_supported(&olean));
    ltar_roundtrip("closures", &olean)
}

/// The hash `ExprHash.unpacked.trace` was unpacked with, as Lake's `Module.unpackLtar` passes it:
/// the archives were packed with `-s`, without the trace's own.
const EXPR_HASH_HASH: u64 = 0x4e3c_9d2a_7b1f_6085;

/// `Module.packLtar`'s arguments for the `ExprHash` module (Lake v4.37.0).
const EXPR_HASH_ARGS: [&str; 9] = [
    "-i",
    "0",
    "ExprHash.olean",
    "-i",
    "0",
    "ExprHash.olean.server",
    "-i",
    "0",
    "ExprHash.olean.private",
];

/// spec 004 FR26: a version 4 module packs as Lake v4.37.0 packs one with stock leantar 0.1.21,
/// byte for byte.
#[test]
fn a_v4_module_packs_as_stock_leantar_0_1_21_packs_it() {
    let out = pack(&fixtures(), "ExprHash.trace", &EXPR_HASH_ARGS, false);
    assert!(
        out == read("ExprHash.ltar"),
        "slean's archive differs from stock's"
    );
}

/// spec 004 FR26: stock leantar 0.1.21's archive of a version 4 module unpacks to its parts and to
/// the trace stock leantar unpacks, given the hash as Lake v4.37.0 gives it.
#[test]
fn a_stock_0_1_21_archive_of_a_v4_module_unpacks_as_stock_unpacks_it() {
    let dir = unpack("v4-stock", read("ExprHash.ltar"), Some(EXPR_HASH_HASH));
    for part in EXPR_HASH {
        assert!(
            std::fs::read(dir.join(part)).unwrap() == read(part),
            "{part}"
        );
    }
    assert_eq!(
        std::fs::read(dir.join("ExprHash.trace")).unwrap(),
        read("ExprHash.unpacked.trace")
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 004 FR26: a module with closures packs as stock leantar 0.1.21 packs it, each file without
/// `lgz`, and stock's archive of it unpacks to its files.
#[test]
fn a_module_with_closures_packs_and_unpacks_as_stock_leantar_0_1_21_does() {
    let src = expr_hash_module("closures-stock", &with_closure(read(EXPR_HASH[0])));
    let out = pack(&src, "ExprHash.trace", &EXPR_HASH_ARGS, false);
    assert!(
        out == read("ExprHash.closures.ltar"),
        "slean's archive differs from stock's"
    );
    let dst = unpack(
        "closures-stock-dst",
        read("ExprHash.closures.ltar"),
        Some(EXPR_HASH_HASH),
    );
    for part in EXPR_HASH {
        assert!(
            std::fs::read(dst.join(part)).unwrap() == std::fs::read(src.join(part)).unwrap(),
            "{part}"
        );
    }
    assert_eq!(
        std::fs::read(dst.join("ExprHash.trace")).unwrap(),
        read("ExprHash.unpacked.trace")
    );
    let _ = std::fs::remove_dir_all(&src);
    let _ = std::fs::remove_dir_all(&dst);
}

const ARRAYS: [&str; 2] = ["ScalarArray.olean", "WideScalarArray.olean"];

/// spec 004 FR26: `.olean`s holding a `ByteArray` and `FloatArray`s pack as stock leantar 0.1.21
/// packs them, byte for byte, and stock's archive unpacks to them and to the trace stock unpacks.
#[test]
fn scalar_arrays_pack_and_unpack_as_stock_leantar_0_1_21_does() {
    let out = pack(&fixtures(), "Arrays.trace", &ARRAYS, true);
    assert!(
        out == read("Arrays.ltar"),
        "slean's archive differs from stock's"
    );
    let dir = unpack("arrays-stock", read("Arrays.ltar"), None);
    for file in ARRAYS {
        assert!(
            std::fs::read(dir.join(file)).unwrap() == read(file),
            "{file}"
        );
    }
    assert_eq!(
        std::fs::read(dir.join("Arrays.trace")).unwrap(),
        read("Arrays.unpacked.trace")
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 004 FR26: the files leantar writes are readable and writable by their owner alone, as
/// stock leantar's (`tempfile`'s files) are.
#[cfg(unix)]
#[test]
fn unpacked_files_are_their_owner_s_alone_as_stock_leantar_s_are() {
    use std::os::unix::fs::PermissionsExt;
    let dir = unpack("modes", read("ExprHash.ltar"), Some(EXPR_HASH_HASH));
    for file in EXPR_HASH.iter().chain(&["ExprHash.trace"]) {
        let mode = std::fs::metadata(dir.join(file))
            .unwrap()
            .permissions()
            .mode();
        assert_eq!(mode & 0o777, 0o600, "{file}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}
