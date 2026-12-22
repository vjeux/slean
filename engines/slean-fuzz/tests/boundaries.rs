//! spec 003 FR18: every untrusted-input boundary takes mutated inputs (bits, words set to
//! boundary values, plausible pointers and offsets, truncations, chunks deleted, duplicated and
//! swapped) and accepts or refuses each, never panicking: `.olean` regions as Lean's reader
//! validates them and as slean-olean decodes them, `.slean-regions` archives, JSON texts, REPL
//! sessions and language server input. The seeds are
<<<<<<< branch
//! written by slean's own writers from two modules compiled by `$LEAN_SYSROOT`'s Lean v4.37.0
//! (the binary-format suites are skipped without it); each case's input is the same on every run
||||||| base
//! written by slean's own writers from two modules compiled by `$LEAN_SYSROOT`'s Lean v4.36.0
//! (the binary-format suites are skipped without it); each case's input is the same on every run
=======
//! written by slean's own writers from two modules compiled by `$LEAN_SYSROOT`'s Lean v4.36.0
//! (spec 004 FR71); each case's input is the same on every run
>>>>>>> main
//! (`slean_fuzz::run::input` gives a failing case's back). `SLEAN_FUZZ_CASES=N` runs N mutations
//! per suite instead of the defaults, which keep the whole file to a few seconds.

use slean_fuzz::run::run;
use slean_fuzz::seeds;
use slean_fuzz::targets::{self, Outcome};
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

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

<<<<<<< branch
/// The compiled modules and `.olean` seeds; `None`, the suite skipped, without a Lean v4.37.0 in
/// `LEAN_SYSROOT`.
||||||| base
/// The compiled modules and `.olean` seeds; `None`, the suite skipped, without a Lean v4.36.0 in
/// `LEAN_SYSROOT`.
=======
/// The compiled modules and `.olean` seeds; `None` when the run may skip it without stock
/// Lean.
>>>>>>> main
fn fixture() -> Option<&'static Fixture> {
    static F: OnceLock<Option<Fixture>> = OnceLock::new();
    F.get_or_init(|| {
<<<<<<< branch
        let Some(root) = std::env::var_os("LEAN_SYSROOT").map(PathBuf::from) else {
            eprintln!("skipped: no LEAN_SYSROOT (Lean v4.37.0's toolchain)");
            return None;
        };
        let out = std::process::Command::new(root.join("bin/lean"))
            .arg("--version")
            .output()
            .ok()?;
        if !String::from_utf8_lossy(&out.stdout).contains("version 4.36.0,") {
            eprintln!("skipped: LEAN_SYSROOT is not Lean v4.37.0");
            return None;
        }
||||||| base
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
=======
        let root = slean_test_env::stock_lean()?;
>>>>>>> main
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

/// spec 003 FR18, spec 017 FR22: `.slean-regions` archives: their tables, and each entry's
/// region read through them.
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

/// spec 003 FR18, spec 017 FR44, FR54: `.slean` module packs: the parts `lean` builds from one
/// (data, then IR) read through, and its tables, `.ilean` section and trace records.
#[test]
fn slean_packs_read_or_refuse() {
    let Some(f) = fixture() else { return };
    let dir = scratch("packs");
    let seeds = seeds::packs(&f.modules).unwrap();
    let run_dir = dir.join("run");
    let start = std::time::Instant::now();
    let r = run("slean_pack", &seeds, cases(1000), |b| {
        targets::slean_pack(b, &run_dir)
    });
    report("slean_pack", &r, seeds.len(), start);
    remove(&dir);
}

/// spec 003 FR18: the cases of [`slean_packs_read_or_refuse`] that panicked, each read or
/// refused now: a part whose constants run backwards (682), a trailing slot's directory past the
/// address space (709), a constructor row no Lean object is (871), an expression's bound
/// variable past `Expr.mkData`'s range, its internal panic (3243).
#[test]
fn slean_pack_cases_that_panicked_read_or_refuse() {
    let Some(f) = fixture() else { return };
    let seeds = seeds::packs(&f.modules).unwrap();
    let dir = scratch("pack-cases");
    for case in [682, 709, 871, 3243] {
        let input = slean_fuzz::run::input("slean_pack", &seeds, case);
        let _ = targets::slean_pack(&input, &dir);
    }
    remove(&dir);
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
        "json" => Box::new(targets::json),
        "repl" => Box::new(targets::repl),
        "lsp" => Box::new(targets::lsp),
        "slean_pack" => Box::new(|b| targets::slean_pack(b, &scratch("replay-run"))),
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
                "json" => seeds::json(),
                "lsp" => seeds::lsp(),
                "slean_pack" => seeds::packs(&f.modules).unwrap(),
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
/// Lean v4.37.0 does) on a thread of 2 MiB of stack (a million levels of arrays; objects, and both, 200,000), the nesting kept off the machine stack, and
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
