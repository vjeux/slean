//! spec 003 FR18: every untrusted-input boundary takes mutated inputs (bits, words set to
//! boundary values, plausible pointers and offsets, truncations, chunks deleted, duplicated and
//! swapped) and accepts or refuses each, never panicking: `.olean` regions as Lean's reader
//! validates them and as slean-olean decodes them, `.slean-regions` archives, `.slean` value
//! stores, databases, heap image sections and sealed images, and JSON texts. The seeds are
//! written by slean's own writers from two modules compiled by `$LEAN_SYSROOT`'s Lean v4.36.0
//! (the binary-format suites are skipped without it); each case's input is the same on every run
//! (`slean_fuzz::run::input` gives a failing case's back). `SLEAN_FUZZ_CASES=N` runs N mutations
//! per suite instead of the defaults, which keep the whole file to a few seconds.

use slean_fuzz::run::run;
use slean_fuzz::seeds;
use slean_fuzz::targets::{self, Outcome};
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

/// Lean's compiled `String.quote`, which this test is linked without: `Json.parse` quotes a
/// duplicate object key in its error message, and the key unquoted serves (the argument is owned).
#[unsafe(no_mangle)]
pub extern "C" fn l_String_quote(
    s: *mut slean_rt::lean::lean_object,
) -> *mut slean_rt::lean::lean_object {
    s
}

/// Lean's compiled `Std.Format.pretty`, which this test is linked without: the REPL renders an
/// error's JSON with it, and an empty text serves (the owned arguments are left alone).
#[unsafe(no_mangle)]
pub extern "C" fn l_Std_Format_pretty(
    _f: *mut slean_rt::lean::lean_object,
    _width: *mut slean_rt::lean::lean_object,
    _indent: *mut slean_rt::lean::lean_object,
    _column: *mut slean_rt::lean::lean_object,
) -> *mut slean_rt::lean::lean_object {
    // SAFETY: zero bytes of text, and the runtime's allocator needs no setup in this process.
    unsafe { slean_rt::lean::lean_mk_string_from_bytes(c"".as_ptr(), 0) }
}

/// Lean's compiled `IO.Error.toString`, which this test is linked without: the language server's
/// framing puts an error's text into its own, and an empty text serves (the owned argument is
/// left alone).
#[unsafe(no_mangle)]
pub extern "C" fn lean_io_error_to_string(
    _e: *mut slean_rt::lean::lean_object,
) -> *mut slean_rt::lean::lean_object {
    // SAFETY: zero bytes of text, and the runtime's allocator needs no setup in this process.
    unsafe { slean_rt::lean::lean_mk_string_from_bytes(c"".as_ptr(), 0) }
}

/// The mutations per suite: `SLEAN_FUZZ_CASES`, else `default`.
fn cases(default: usize) -> usize {
    std::env::var("SLEAN_FUZZ_CASES")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(default)
}

/// This process's scratch directory `tag`.
fn scratch(tag: &str) -> PathBuf {
    std::env::temp_dir()
        .join(format!("slean-fuzz-{}", std::process::id()))
        .join(tag)
}

/// What the binary-format suites start from.
struct Fixture {
    modules: PathBuf,
    lib: PathBuf,
    oleans: Vec<Vec<u8>>,
}

/// The compiled modules and `.olean` seeds; `None`, the suite skipped, without a Lean v4.36.0 in
/// `LEAN_SYSROOT`.
fn fixture() -> Option<&'static Fixture> {
    static F: OnceLock<Option<Fixture>> = OnceLock::new();
    F.get_or_init(|| {
        let Some(root) = std::env::var_os("LEAN_SYSROOT").map(PathBuf::from) else {
            eprintln!("skipped: no LEAN_SYSROOT (Lean v4.36.0's toolchain)");
            return None;
        };
        let out = std::process::Command::new(root.join("bin/lean"))
            .arg("--version")
            .output()
            .ok()?;
        if !String::from_utf8_lossy(&out.stdout).contains("version 4.36.0,") {
            eprintln!("skipped: LEAN_SYSROOT is not Lean v4.36.0");
            return None;
        }
        let modules = seeds::compile(&root, &scratch("modules")).unwrap();
        let lib = root.join("lib/lean");
        let oleans = seeds::oleans(&modules, &lib).unwrap();
        Some(Fixture {
            modules,
            lib,
            oleans,
        })
    })
    .as_ref()
}

fn report(name: &str, r: &slean_fuzz::run::Report, seeds: usize, start: std::time::Instant) {
    eprintln!(
        "{name}: {} cases in {:.2?}; seeds accepted {}/{seeds}; mutated accepted {}, refused {}",
        r.cases,
        start.elapsed(),
        r.seeds_accepted,
        r.accepted,
        r.refused
    );
    assert_eq!(r.seeds_accepted, seeds, "{name}: a seed was refused");
}

/// spec 003 FR18, spec 017 FR22: `.olean` regions validated as `lean_compacted_region_read`
/// validates them, and decoded through slean-olean's views when they validate.
#[test]
fn olean_regions_are_validated_or_refused() {
    let Some(f) = fixture() else { return };
    let start = std::time::Instant::now();
    let r = run(
        "olean_region",
        &f.oleans,
        cases(2000),
        targets::olean_region,
    );
    report("olean_region", &r, f.oleans.len(), start);
}

/// spec 003 FR18: `.olean` files read through slean-olean's bounds-checked views, validated or
/// not: module data, constants and extension entries decode or fail with an error.
#[test]
fn olean_files_decode_or_refuse() {
    let Some(f) = fixture() else { return };
    let start = std::time::Instant::now();
    let r = run("olean_decode", &f.oleans, cases(500), targets::olean_decode);
    report("olean_decode", &r, f.oleans.len(), start);
}

/// spec 003 FR18, spec 017 FR22: `.slean-regions` archives, plain and content-addressed: their
/// tables, and each entry's region read through them.
#[test]
fn region_archives_open_or_refuse() {
    let Some(f) = fixture() else { return };
    let dir = scratch("archives");
    let seeds = seeds::archives(&f.modules, &f.lib, &dir).unwrap();
    let run_dir = dir.join("run");
    let start = std::time::Instant::now();
    let r = run("regions_archive", &seeds, cases(1000), |b| {
        targets::regions_archive(b, &run_dir)
    });
    report("regions_archive", &r, seeds.len(), start);
}

/// spec 003 FR18, spec 018 FR12, spec 038 FR7: `.slean` value stores, shipped and local: decoded
/// whole and segment by segment (`values::Lazy`), each module's files re-compacted.
#[test]
fn value_stores_decode_or_refuse() {
    let Some(f) = fixture() else { return };
    let seeds = seeds::stores(&f.modules).unwrap();
    let start = std::time::Instant::now();
    let r = run("store", &seeds, cases(800), targets::store);
    report("store", &r, seeds.len(), start);
}

/// spec 003 FR18, spec 018: database files opened, checked whole, and read back when valid.
#[test]
fn databases_open_or_refuse() {
    let Some(f) = fixture() else { return };
    let seeds = seeds::databases(&f.modules).unwrap();
    let dir = scratch("databases");
    let start = std::time::Instant::now();
    let r = run("database", &seeds, cases(100), |b| {
        targets::database(b, &dir)
    });
    report("database", &r, seeds.len(), start);
}

/// spec 003 FR18, spec 011 FR16: heap image data sections validated as slean-image validates
/// them after their MAC.
#[test]
fn image_sections_validate_or_refuse() {
    let Some(f) = fixture() else { return };
    let seeds = seeds::image_sections(&f.oleans);
    let start = std::time::Instant::now();
    let r = run("image_section", &seeds, cases(3000), targets::image_section);
    report("image_section", &r, seeds.len(), start);
}

/// spec 003 FR18, spec 011 FR11: a sealed image is accepted unchanged only; every mutation of it
/// fails its MAC.
#[test]
fn sealed_images_open_only_unchanged() {
    let Some(f) = fixture() else { return };
    let (_, sealed) = seeds::image_trailers(&f.oleans);
    let start = std::time::Instant::now();
    let r = run("image_sealed", &sealed, cases(2000), |b| {
        let o = targets::image_sealed(b);
        assert!(
            o == Outcome::Refused || sealed.iter().any(|s| s.as_slice() == b),
            "a changed sealed image was accepted"
        );
        o
    });
    report("image_sealed", &r, sealed.len(), start);
}

/// spec 003 FR18: JSON texts (the language server's messages and the REPL's commands) parse or
/// fail with Lean's `Json.parse` error.
#[test]
fn json_texts_parse_or_refuse() {
    let seeds = seeds::json();
    let start = std::time::Instant::now();
    let r = run("json", &seeds, cases(4000), targets::json);
    report("json", &r, seeds.len(), start);
}

/// The scratch directories are removed at the end of each suite that made one; this keeps the
/// compiled modules' directory for the process.
#[allow(dead_code)]
fn remove(dir: &Path) {
    let _ = std::fs::remove_dir_all(dir);
}

/// `SLEAN_FUZZ_REPLAY=<suite>:<case>` runs that case of a suite alone (its number is in the
/// failure's message, or in `<temp>/slean-fuzz/<suite>.case` after an abort), and
/// `SLEAN_FUZZ_REPLAY=<suite>:<file>` runs a file's bytes (a cargo-fuzz artifact); nothing
/// otherwise.
#[test]
fn replay() {
    let Ok(spec) = std::env::var("SLEAN_FUZZ_REPLAY") else {
        return;
    };
    let (suite, which) = spec
        .split_once(':')
        .expect("SLEAN_FUZZ_REPLAY=<suite>:<case or file>");
    let target: Box<dyn Fn(&[u8]) -> Outcome> = match suite {
        "olean_region" => Box::new(targets::olean_region),
        "olean_decode" => Box::new(targets::olean_decode),
        "regions_archive" => Box::new(|b| targets::regions_archive(b, &scratch("replay-run"))),
        "store" => Box::new(targets::store),
        "database" => Box::new(|b| targets::database(b, &scratch("replay-run"))),
        "image_section" => Box::new(targets::image_section),
        "image_sealed" => Box::new(targets::image_sealed),
        "json" => Box::new(targets::json),
        "repl" => Box::new(targets::repl),
        "lsp" => Box::new(targets::lsp),
        s => panic!("no suite {s}"),
    };
    let input = match which.parse::<usize>() {
        Err(_) => std::fs::read(which).unwrap(),
        Ok(case) => {
            let f = fixture().expect("the binary-format suites need LEAN_SYSROOT");
            let dir = scratch("replay");
            let seeds = match suite {
                "olean_region" | "olean_decode" => f.oleans.clone(),
                "regions_archive" => seeds::archives(&f.modules, &f.lib, &dir).unwrap(),
                "store" => seeds::stores(&f.modules).unwrap(),
                "database" => seeds::databases(&f.modules).unwrap(),
                "image_section" => seeds::image_sections(&f.oleans),
                "image_sealed" => seeds::image_trailers(&f.oleans).1,
                "json" => seeds::json(),
                "lsp" => seeds::lsp(),
                _ => seeds::repl(),
            };
            let input = slean_fuzz::run::input(suite, &seeds, case);
            let saved = slean_fuzz::run::dir().join(format!("{suite}.{case}.bin"));
            let _ = std::fs::create_dir_all(slean_fuzz::run::dir());
            std::fs::write(&saved, &input).unwrap();
            eprintln!("saved in {}", saved.display());
            input
        }
    };
    eprintln!("{suite} {which}: {} bytes", input.len());
    eprintln!("{suite} {which}: {:?}", target(&input));
}

/// spec 003 FR18, spec 034 FR1: REPL sessions: each query read up to its blank line and parsed
/// as the reference REPL parses one, or refused with its error.
#[test]
fn repl_inputs_parse_or_refuse() {
    let seeds = seeds::repl();
    let start = std::time::Instant::now();
    let r = run("repl", &seeds, cases(3000), targets::repl);
    report("repl", &r, seeds.len(), start);
}

/// spec 003 FR18: `Json.parse` reads arrays and objects nested a million levels deep (as stock
/// Lean v4.36.0 does) on a thread of 2 MiB of stack (a million levels of arrays; objects, and both, 200,000), the nesting kept off the machine stack, and
/// so does a value's printing and freeing.
#[test]
fn json_nesting_stays_off_the_stack() {
    let (n, m) = (1_000_000, 200_000);
    let inputs = [
        format!("{}{}", "[".repeat(n), "]".repeat(n)),
        format!("{}1{}", "{\"a\":".repeat(m), "}".repeat(m)),
        format!("{}0{}", "[{\"k\":".repeat(m / 2), "}]".repeat(m / 2)),
    ];
    let outcomes = std::thread::Builder::new()
        .stack_size(2 << 20)
        .spawn(move || {
            inputs
                .iter()
                .map(|s| targets::json(s.as_bytes()))
                .collect::<Vec<_>>()
        })
        .unwrap()
        .join()
        .unwrap();
    assert_eq!(outcomes, [Outcome::Accepted; 3]);
}

/// spec 003 FR18: a language server's input: framed messages (header fields, `Content-Length`,
/// the JSON-RPC message) read one after another, or refused with an error.
#[test]
fn lsp_messages_read_or_refuse() {
    let seeds = seeds::lsp();
    let start = std::time::Instant::now();
    let r = run("lsp", &seeds, cases(3000), targets::lsp);
    report("lsp", &r, seeds.len(), start);
}
