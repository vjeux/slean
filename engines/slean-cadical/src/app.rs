//! CaDiCaL's command-line application in Rust: `App` of CaDiCaL 3.0.1's src/cadical.cpp (MIT),
//! over the library cadical-sys compiles (spec 028 DEC-3). It is the toolchain's `bin/cadical`, a
//! link to the multi-call binary, which `bv_decide`'s external path runs (`External.satQuery`:
//! `cadical <problem> <proof> --<configuration> --lrat --quiet --shrink=0 --binary=<0|1>`), so no
//! release binary is shipped. `App::main`'s grammar for the options its solving path reads, in its
//! order: the options, the limits, the proof trace, the DIMACS input, `solve`, the proof closed,
//! then the result (`s SATISFIABLE` and `print_witness`'s `v` lines, `s UNSATISFIABLE` or
//! `c UNKNOWN`) and the exit code (10, 20 or 0). Like the library it is built `QUIET`: it prints no
//! message (`-q`, `-v` and the color options are accepted and change nothing). What the App does
//! besides solving one DIMACS file is refused with exit code 1, naming the option: usage and build
//! information, standard input and output (`-`), compressed files, solution, result, output and
//! extension files (`-r`, `-w`, `-o`, `-e`), optimization, preprocessing and local-search rounds
//! (`-O`, `-P`, `-L`) and `--less`.
//!
//! Tier 1 (SAFETY.md): the solver's `FILE *` member functions by their symbols (as the crate's
//! in-process path calls them) and libc's `fopen`.

use super::ffi;
use super::{
    CFile, CSolver, fclose, solver_close_proof_trace, solver_read_dimacs, solver_trace_proof,
};
use cxx::UniquePtr;
use std::ffi::{CString, c_char, c_int};
use std::io::Write;

unsafe extern "C" {
    fn fopen(path: *const c_char, mode: *const c_char) -> *mut CFile;
}

/// `App::main` (`main`'s `app.main (argc, argv)`): the arguments after the program name, and the
/// exit code. An `APPERR` prints `cadical: error: <message>` (`Solver::error`) and exits with 1.
pub fn main(args: &[String]) -> i32 {
    match run(args) {
        Ok((code, out)) => {
            let mut stdout = std::io::stdout().lock();
            let _ = stdout.write_all(out.as_bytes());
            let _ = stdout.flush();
            code
        }
        Err(message) => {
            let _ = std::io::stdout().flush();
            eprintln!("cadical: error: {message}");
            1
        }
    }
}

/// What `App::main` refuses here, naming the option.
fn unsupported(a: &str) -> String {
    format!("slean's cadical does not support '{a}' (it solves one DIMACS file)")
}

/// `App::most_likely_existing_cnf_file`.
fn most_likely_existing_cnf_file(path: &str) -> bool {
    std::path::Path::new(path).exists()
        && ["", ".gz", ".xz", ".bz2", ".7z", ".lzma"]
            .iter()
            .any(|z| path.ends_with(&format!(".dimacs{z}")) || path.ends_with(&format!(".cnf{z}")))
}

/// `File::writable`'s verdict: a path to an existing writable file, or a new file in a writable
/// directory.
fn writable(path: &str) -> bool {
    if path.is_empty() || path.ends_with('/') {
        return false;
    }
    let p = std::path::Path::new(path);
    match std::fs::metadata(p) {
        Ok(m) => !m.is_dir() && !m.permissions().readonly(),
        Err(_) => {
            let dir = match p.parent() {
                Some(d) if !d.as_os_str().is_empty() => d,
                _ => std::path::Path::new("."),
            };
            std::fs::metadata(dir).is_ok_and(|m| m.is_dir() && !m.permissions().readonly())
        }
    }
}

/// The App's compressed-file suffixes, which it reads and writes through external programs.
fn compressed(path: &str) -> bool {
    [".gz", ".bz2", ".xz", ".lzma", ".7z"]
        .iter()
        .any(|z| path.ends_with(z))
}

/// `is_color_option` and `is_no_color_option`.
fn color_option(a: &str) -> bool {
    let colors = ["--color", "--colors", "--colour", "--colours"];
    colors.iter().any(|c| {
        a == *c
            || ["=1", "=true", "=0", "=false"]
                .iter()
                .any(|v| a == format!("{c}{v}"))
    }) || colors
        .iter()
        .any(|c| a == format!("--no-{}", c.trim_start_matches("--")))
}

/// `parse_int_str`.
fn parse_int(s: &str) -> Option<i32> {
    s.parse().ok()
}

/// `App::print_witness`: `v` lines of the literals `1..=max_var` by their values, then `0`, each
/// line at most 78 characters wide.
pub fn witness_lines(max_var: i32, mut val: impl FnMut(i32) -> i32) -> String {
    let mut out = String::new();
    let (mut c, mut i) = (0usize, 0i32);
    loop {
        if c == 0 {
            out.push('v');
            c = 1;
        }
        let tmp = if i == max_var {
            0
        } else {
            i += 1;
            if val(i) < 0 { -i } else { i }
        };
        let s = format!(" {tmp}");
        if c + s.len() > 78 {
            out.push_str("\nv");
            c = 1;
        }
        out.push_str(&s);
        c += s.len();
        if tmp == 0 {
            break;
        }
    }
    if c != 0 {
        out.push('\n');
    }
    out
}

/// `App::main` without printing: the exit code and the standard output, or an `APPERR`'s message.
pub fn run(args: &[String]) -> Result<(i32, String), String> {
    if let [a] = args {
        match a.as_str() {
            "--version" => return Ok((0, format!("{}\n", ffi::version()))),
            "-h" | "--help" | "--build" | "--copyright" => return Err(unsupported(a)),
            _ => {}
        }
    }
    let mut solver: UniquePtr<ffi::Solver> = ffi::constructor();
    let raw = solver.as_mut_ptr() as *mut CSolver;
    let (mut dimacs, mut proof): (Option<&str>, Option<&str>) = (None, None);
    let (mut witness, mut status) = (true, true);
    let (mut strict, mut force) = (1, false);
    let mut limits: [(&str, &str, Option<(i32, String)>); 3] = [
        ("-c", "conflicts", None),
        ("-d", "decisions", None),
        ("-t", "time", None),
    ];
    let mut i = 0;
    while i < args.len() {
        let a = args[i].as_str();
        match a {
            "-h" | "--help" | "--build" | "--version" | "--copyright" => {
                return Err(format!("can only use '{a}' as single first option"));
            }
            "-" | "-r" | "-w" | "-o" | "-e" | "--less" => return Err(unsupported(a)),
            _ if color_option(a) => {}
            "--witness" | "--witness=true" | "--witness=1" => witness = true,
            "-n" | "--no-witness" | "--witness=false" | "--witness=0" => witness = false,
            "--status" | "--status=true" | "--status=1" => status = true,
            "--no-status" | "--status=false" | "--status=0" => status = false,
            "-c" | "-d" | "-t" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    return Err(format!("argument to '{a}' missing"));
                };
                let slot = limits.iter_mut().find(|(f, _, _)| *f == a).expect("listed");
                let what = match a {
                    "-c" => "conflict limits",
                    "-d" => "decision limits",
                    _ => "time limit",
                };
                if let Some((_, prev)) = &slot.2 {
                    return Err(format!("multiple {what} '{a} {prev}' and '{a} {v}'"));
                }
                // The App's message for `-t` names `-d` (CaDiCaL 3.0.1's src/cadical.cpp, as 2.1.2's).
                let shown = if a == "-t" { "-d" } else { a };
                let n = parse_int(v).ok_or(format!("invalid argument in '{shown} {v}'"))?;
                if n < 0 {
                    return Err(format!(
                        "invalid {} limit",
                        match a {
                            "-c" => "conflict",
                            "-d" => "decision",
                            _ => "time",
                        }
                    ));
                }
                slot.2 = Some((n, v.clone()));
            }
            "-q" | "-v" => {}
            "-f" | "--force" | "--force=1" | "--force=true" => {
                strict = 0;
                force = true;
            }
            "--strict" | "--strict=1" | "--strict=true" => strict = 2,
            _ if ["-O", "-P", "-L"].iter().any(|p| a.starts_with(p)) => {
                return Err(unsupported(a));
            }
            _ if a.starts_with("--") && ffi::is_valid_configuration(a[2..].to_string()) => {
                ffi::configure(&mut solver, a[2..].to_string());
            }
            // `--quiet` and `--verbose`, which cadical-sys's QUIET build leaves out.
            _ if super::quiet_option(a) => {}
            _ if ffi::set_long_option(&mut solver, a.to_string()) => {}
            _ if a.starts_with('-') => return Err(format!("invalid option '{a}'")),
            _ if proof.is_some() => return Err("too many arguments".into()),
            _ if dimacs.is_some() => {
                if !force && most_likely_existing_cnf_file(a) {
                    return Err(format!(
                        "DRAT proof file '{a}' most likely existing CNF (use '-f')"
                    ));
                }
                if !writable(a) {
                    return Err(format!("DRAT proof file '{a}' not writable"));
                }
                proof = Some(a);
            }
            _ => dimacs = Some(a),
        }
        i += 1;
    }
    let Some(dimacs) = dimacs else {
        return Err(unsupported("<stdin>"));
    };
    if !std::path::Path::new(dimacs).exists() {
        return Err(format!("DIMACS input file '{dimacs}' does not exist"));
    }
    if proof == Some(dimacs) {
        return Err(format!(
            "DIMACS input file '{dimacs}' also specified as DRAT proof file"
        ));
    }
    if let Some(p) = [Some(dimacs), proof]
        .into_iter()
        .flatten()
        .find(|p| compressed(p))
    {
        return Err(unsupported(p));
    }
    // The limits, in the App's order: the time limit, which begins here (the App's alarm says that it's over, and its search asks for that: `App::terminate`), then
    // the conflict and decision limits. (An alarm of no seconds never comes.)
    let since = std::time::Instant::now();
    let limit = limits[2]
        .2
        .as_ref()
        .map(|(secs, _)| u64::from(secs.unsigned_abs()));
    let limit = limit
        .filter(|&secs| secs > 0)
        .map(std::time::Duration::from_secs);
    for (_, name, v) in &limits[..2] {
        if let Some((n, _)) = v {
            ffi::limit(&mut solver, name.to_string(), *n);
        }
    }
    let cstr = |s: &str| CString::new(s).map_err(|_| format!("'{s}': a NUL in the path"));
    // (`File::write`'s: a binary proof on Windows, where "w" writes each byte 10 as 13 10)
    let mode_w = cstr("wb")?;
    let mode_r = cstr("r")?;
    // `trace_proof (proof_path)`.
    let mut proof_file: *mut CFile = std::ptr::null_mut();
    if let Some(p) = proof {
        let path = cstr(p)?;
        // SAFETY: NUL-terminated path and mode.
        proof_file = unsafe { fopen(path.as_ptr(), mode_w.as_ptr()) };
        // SAFETY: a live solver in its configuring state; the file stays open until the trace is
        // closed below.
        if proof_file.is_null() || !unsafe { solver_trace_proof(raw, proof_file, path.as_ptr()) } {
            return Err(format!("can not open and write proof trace to '{p}'"));
        }
    }
    // `read_dimacs (dimacs_path, max_var, force_strict_parsing, ...)`.
    let name = cstr(dimacs)?;
    // SAFETY: NUL-terminated path and mode.
    let input = unsafe { fopen(name.as_ptr(), mode_r.as_ptr()) };
    if input.is_null() {
        return Err(format!("DIMACS input file '{dimacs}' does not exist"));
    }
    let mut max_var: c_int = 0;
    // SAFETY: a live solver; `input` is open; `max_var` outlives the call.
    let err = unsafe { solver_read_dimacs(raw, input, name.as_ptr(), &mut max_var, strict) };
    // SAFETY: the file opened above, closed once; CaDiCaL does not close files it was given.
    unsafe { fclose(input) };
    if !err.is_null() {
        // SAFETY: CaDiCaL's error message, a NUL-terminated string it keeps alive.
        let e = unsafe { std::ffi::CStr::from_ptr(err) };
        return Err(e.to_string_lossy().into_owned());
    }
    let res = super::solve(&mut solver, &mut || {
        limit.is_some_and(|limit| since.elapsed() >= limit)
    });
    if !proof_file.is_null() {
        // SAFETY: a live solver with an open proof trace; the file closed once, after it.
        unsafe {
            solver_close_proof_trace(raw, false);
            fclose(proof_file);
        }
    }
    let mut out = String::new();
    if res == 10 {
        if status {
            out.push_str("s SATISFIABLE\n");
        }
        if witness {
            out.push_str(&witness_lines(max_var, |l| ffi::val(&mut solver, l)));
        }
    } else if res == 20 && status {
        out.push_str("s UNSATISFIABLE\n");
    } else if status {
        out.push_str("c UNKNOWN\n");
    }
    Ok((res, out))
}

#[cfg(test)]
mod tests {
    /// spec 028 DEC-3: the witness as CaDiCaL's `App::print_witness` prints it: `v` lines of at
    /// most 78 characters, the literals by their values, ending with `0`.
    #[test]
    fn the_witness_is_printed_as_cadical_prints_it() {
        assert_eq!(super::witness_lines(0, |_| 1), "v 0\n");
        assert_eq!(
            super::witness_lines(3, |l| if l == 2 { -1 } else { 1 }),
            "v 1 -2 3 0\n"
        );
        let w = super::witness_lines(40, |l| if l % 2 == 0 { -1 } else { 1 });
        let lines: Vec<&str> = w.lines().collect();
        assert!(
            lines.iter().all(|l| l.starts_with('v') && l.len() <= 78),
            "{w}"
        );
        // A line breaks only where the next literal would pass 78 characters.
        for pair in lines.windows(2) {
            let next = pair[1].split_whitespace().nth(1).unwrap();
            assert!(pair[0].len() + 1 + next.len() > 78, "{w}");
        }
        assert!(w.ends_with(" 0\n"));
        let lits: Vec<i32> = w
            .split_whitespace()
            .filter(|t| *t != "v")
            .map(|t| t.parse().unwrap())
            .collect();
        let expected: Vec<i32> = (1..=40)
            .map(|l| if l % 2 == 0 { -l } else { l })
            .chain([0])
            .collect();
        assert_eq!(lits, expected);
    }

    /// spec 028 DEC-3: on random 3-SAT problems around the threshold (satisfiable and not), with
    /// text and binary LRAT proofs, the port prints, exits and proves exactly as Lean v4.37.0's
    /// `cadical` binary, CaDiCaL 3.0.1 (spec 004 FR71).
    #[test]
    fn the_app_answers_as_lean_s_cadical_binary() {
        let Some(stock) = slean_test_env::stock_lean() else {
            return;
        };
        let bin = stock.join("bin/cadical");
        let dir = std::env::temp_dir().join(format!("slean-cadical-diff-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let mut random = slean_base::random::Random::new(0x5eed);
        let mut next = move || random.bits() as u32;
        let mut verdicts = std::collections::BTreeSet::new();
        for (k, n) in [20u32, 40, 60, 80, 100, 120].into_iter().enumerate() {
            let m = n * 426 / 100;
            let mut text = format!("p cnf {n} {m}\n");
            for _ in 0..m {
                for _ in 0..3 {
                    let v = (next() % n + 1) as i64;
                    let l = if next() % 2 == 0 { v } else { -v };
                    text.push_str(&format!("{l} "));
                }
                text.push_str("0\n");
            }
            let cnf = dir.join(format!("p{k}.dimacs"));
            std::fs::write(&cnf, &text).unwrap();
            for (mode, binary) in [("--unsat", 0), ("--sat", 1), ("--default", 0)] {
                let ours = dir.join(format!("p{k}{mode}.ours.lrat"));
                let theirs = dir.join(format!("p{k}{mode}.theirs.lrat"));
                let args = |proof: &std::path::Path| -> Vec<String> {
                    vec![
                        cnf.to_string_lossy().into_owned(),
                        proof.to_string_lossy().into_owned(),
                        mode.to_string(),
                        "--lrat".into(),
                        "--quiet".into(),
                        "--shrink=0".into(),
                        format!("--binary={binary}"),
                    ]
                };
                let (code, out) = super::run(&args(&ours)).unwrap();
                let o = std::process::Command::new(&bin)
                    .args(args(&theirs))
                    .output()
                    .unwrap();
                assert_eq!(Some(code), o.status.code(), "p{k} {mode}");
                assert_eq!(out, String::from_utf8_lossy(&o.stdout), "p{k} {mode}");
                assert_eq!(
                    std::fs::read(&ours).unwrap(),
                    std::fs::read(&theirs).unwrap(),
                    "p{k} {mode}"
                );
                verdicts.insert(code);
            }
        }
        // The limits: a second for a problem that takes hours, none (which `-t 0` is), and no conflict and no decision at all.
        let hard = {
            let (n, m) = (600u32, 2556);
            let mut text = format!("p cnf {n} {m}\n");
            for _ in 0..m {
                for _ in 0..3 {
                    let v = i64::from(next() % n + 1);
                    text.push_str(&format!("{} ", if next() % 2 == 0 { v } else { -v }));
                }
                text.push_str("0\n");
            }
            let path = dir.join("hard.dimacs");
            std::fs::write(&path, text).unwrap();
            path
        };
        let easy = dir.join("p4.dimacs");
        for (problem, limit, value) in [
            (&hard, "-t", "1"),
            (&easy, "-t", "0"),
            (&hard, "-c", "0"),
            (&hard, "-c", "50"),
            (&hard, "-d", "0"),
            (&hard, "-d", "90"),
        ] {
            let args = [limit, value, "-q", problem.to_str().unwrap()].map(String::from);
            let (code, out) = super::run(&args).unwrap();
            let o = std::process::Command::new(&bin)
                .args(&args)
                .output()
                .unwrap();
            assert_eq!(Some(code), o.status.code(), "{limit} {value}");
            assert_eq!(out, String::from_utf8_lossy(&o.stdout), "{limit} {value}");
            assert_eq!(code == 0, problem == &hard, "{limit} {value}");
        }
        // Both verdicts were exercised.
        assert!(
            verdicts.contains(&10) && verdicts.contains(&20),
            "{verdicts:?}"
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 028 DEC-3, spec 035 FR11: a binary proof stands in the file byte for byte as the solver gives it in memory, whatever system
    /// it is: on Windows each byte 10 in it was two, and `bv_decide` refused the proof.
    #[test]
    fn a_binary_proof_is_in_the_file_as_the_solver_gives_it() {
        let dir = std::env::temp_dir().join(format!("slean-cadical-proof-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        // (no way to put 6 pigeons into 5 holes)
        let (pigeons, holes) = (6, 5);
        let at = |pigeon: i32, hole: i32| pigeon * holes + hole + 1;
        let mut clauses: Vec<Vec<i32>> = (0..pigeons)
            .map(|p| (0..holes).map(|h| at(p, h)).collect())
            .collect();
        for h in 0..holes {
            for p in 0..pigeons {
                clauses.extend((0..p).map(|q| vec![-at(p, h), -at(q, h)]));
            }
        }
        let mut problem = format!("p cnf {} {}\n", pigeons * holes, clauses.len());
        for clause in &clauses {
            let literals = clause.iter().map(|l| format!("{l} ")).collect::<String>();
            problem.push_str(&format!("{literals}0\n"));
        }
        let (cnf, proof) = (dir.join("p.dimacs"), dir.join("p.lrat"));
        std::fs::write(&cnf, &problem).unwrap();
        let options = ["--unsat", "--lrat", "--quiet", "--shrink=0", "--binary=1"];
        let files = [&cnf, &proof].map(|f| f.to_string_lossy().into_owned());
        let args: Vec<String> = files.into_iter().chain(options.map(String::from)).collect();
        assert_eq!(super::main(&args), 20);
        let mut solver = crate::Solver::new();
        assert!(solver.configure("unsat"));
        assert!(options[1..].iter().all(|o| solver.set_long_option(o)));
        assert!(solver.trace_proof_to_memory());
        solver.read_dimacs(problem.as_bytes(), 1).unwrap();
        assert_eq!(solver.solve(&mut || false), crate::UNSATISFIABLE);
        let given = solver.take_proof();
        assert!(
            given.contains(&b'\n'),
            "no byte 10 in {} bytes",
            given.len()
        );
        assert!(std::fs::read(&proof).unwrap() == given);
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// spec 028 DEC-3: `cadical <problem> <proof> <options>` as `bv_decide` runs it: the verdicts,
    /// the witness, a proof file, the exit codes, and a refused option.
    /// spec 028 FR5, DEC-9: the LRAT proof of a problem on which libstdc++ and libc++ break
    /// CaDiCaL's `std::sort` ties differently (tests/verif's `incRefHugeMt_spec`, one of
    /// Verif/runtime/RC.lean's queries). Linux builds CaDiCaL against libstdc++ and gets its proof;
    /// macOS and Windows (llvm-mingw) build it against libc++, as stock Lean does everywhere, and get
    /// stock's. A change of either side's standard library shows here.
    #[test]
    fn the_app_breaks_sort_ties_as_its_standard_library() {
        let dir = std::env::temp_dir().join(format!("slean-cadical-ties-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let cnf = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/data/sort-ties.cnf");
        let proof = dir.join("ties.lrat");
        let args: Vec<String> = [
            cnf.to_string_lossy().into_owned(),
            proof.to_string_lossy().into_owned(),
        ]
        .into_iter()
        .chain(
            ["--unsat", "--lrat", "--quiet", "--shrink=0", "--binary=1"]
                .iter()
                .map(|a| a.to_string()),
        )
        .collect();
        assert_eq!(super::main(&args), 20);
        let bytes = std::fs::read(&proof).unwrap();
        let fnv = bytes.iter().fold(0xcbf2_9ce4_8422_2325u64, |h, b| {
            (h ^ u64::from(*b)).wrapping_mul(0x0100_0000_01b3)
        });
        // (length, FNV-1a 64) of the proof: libstdc++'s, then libc++'s (stock Lean's).
        let expected = if cfg!(target_os = "linux") {
            (985_860, 0xa7e0_9da3_a87c_c042)
        } else {
            (1_009_063, 0x4a71_81be_97dc_c993)
        };
        assert_eq!((bytes.len(), fnv), expected);
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn the_app_solves_as_bv_decide_runs_it() {
        let dir = std::env::temp_dir().join(format!("slean-cadical-app-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let sat = dir.join("sat.dimacs");
        std::fs::write(&sat, "p cnf 2 2\n1 0\n-2 0\n").unwrap();
        let unsat = dir.join("unsat.dimacs");
        std::fs::write(&unsat, "p cnf 1 2\n1 0\n-1 0\n").unwrap();
        let s = |p: &std::path::Path| p.to_string_lossy().into_owned();
        let args = |problem: &std::path::Path, proof: &str, mode: &str| -> Vec<String> {
            [s(problem), proof.to_string()]
                .into_iter()
                .chain(
                    [mode, "--lrat", "--quiet", "--shrink=0", "--binary=0"]
                        .iter()
                        .map(|a| a.to_string()),
                )
                .collect()
        };
        let p1 = s(&dir.join("sat.lrat"));
        assert_eq!(super::main(&args(&sat, &p1, "--sat")), 10);
        let p2 = s(&dir.join("unsat.lrat"));
        assert_eq!(super::main(&args(&unsat, &p2, "--unsat")), 20);
        assert!(std::fs::metadata(&p2).is_ok_and(|m| m.len() > 0));
        let mut bad = args(&unsat, &s(&dir.join("x.lrat")), "--unsat");
        bad.push("--no-such-option".into());
        assert_eq!(super::main(&bad), 1);
        assert_eq!(super::main(&["-".to_string()]), 1);
        let _ = std::fs::remove_dir_all(&dir);
    }
}
