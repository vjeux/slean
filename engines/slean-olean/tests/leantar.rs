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
