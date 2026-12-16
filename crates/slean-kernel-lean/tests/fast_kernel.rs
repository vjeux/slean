//! The fast kernel on `addDecl` (spec 014 FR15), through the toolchain's `lean`
//! (`cargo xtask slean`); skipped, with a note, when the toolchain is not built.

use std::path::PathBuf;
use std::process::Command;

fn lean() -> Option<PathBuf> {
    let p = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../target/slean-toolchain/bin/lean");
    p.exists().then_some(p)
}

const ADD_DECL: &str = "fast_kernel_add_decl.lean";
const QUOT: &str = "fast_kernel_quot.lean";
const LAZY: &str = "fast_kernel_lazy.lean";
const OWN_TERMS: &str = "fast_kernel_own_terms.lean";
const BIG_NUMERAL: &str = "fast_kernel_big_numeral.lean";
const NEGATIVE_LITERAL: &str = "fast_kernel_negative_literal.lean";
const BIG_NAME_NUMBER: &str = "fast_kernel_big_name_number.lean";
const MUTUAL_BLOCK: &str = "fast_kernel_mutual_block.lean";
const OTHER_IMPORTS: &str = "fast_kernel_other_imports.lean";
const WORD_LITERALS: &str = "fast_kernel_word_literals.lean";
const ANONYMOUS_NAME: &str = "fast_kernel_anonymous_name.lean";
const HEARTBEATS: &str = "fast_kernel_heartbeats.lean";
const DIAGNOSTICS: &str = "fast_kernel_diagnostics.lean";
const BIG_PROJECTIONS: &str = "fast_kernel_big_projections.lean";
const LAZY_VALUES: &str = "fast_kernel_lazy_values.lean";
const UNSAFE_BLOCKS: &str = "fast_kernel_unsafe_blocks.lean";
const UNCHECKED_INDUCTIVES: &str = "fast_kernel_unchecked_inductives.lean";
const QUERIES: &str = "fast_kernel_queries.lean";
const EXCEPTIONS: &str = "fast_kernel_exceptions.lean";
const EXCEPTION_ENV: &str = "fast_kernel_exception_env.lean";
const NAT_SIZE: &str = "fast_kernel_nat_size.lean";
const DEPTH: &str = "fast_kernel_depth.lean";

/// spec 014 FR15: a numeral of some 2 M bits in a declaration's terms is decoded for the fast
/// kernel from its limbs: both kernels accept the two theorems over it, and the fast kernel's
/// decoding takes well under the seconds it took through decimal text (7 s for this one; most of
/// an hour for the 33 M bits of Mathlib's `norm_num` on `2 ^ 2 ^ 25 % (2 ^ 25 - 1)`).
#[test]
fn a_big_numeral_is_decoded_in_linear_time() {
    let Some(lean) = lean() else {
        eprintln!("skipped: no target/slean-toolchain/bin/lean (`cargo xtask slean`)");
        return;
    };
    let log =
        std::env::temp_dir().join(format!("slean-fast-kernel-big-{}.log", std::process::id()));
    let _ = std::fs::remove_file(&log);
    let out = run(
        &lean,
        BIG_NUMERAL,
        &[
            ("SLEAN_DEBUG", "fast-kernel-check".into()),
            (
                "SLEAN_LOG",
                format!("fast-kernel={0},fast-kernel-all={0}", log.display()),
            ),
        ],
    );
    let text = std::fs::read_to_string(&log).unwrap_or_else(|e| panic!("the log: {e}\n{out}"));
    let _ = std::fs::remove_file(&log);
    assert!(out.trim().is_empty(), "{out}");
    let line = text
        .lines()
        .find(|l| l.starts_with("slean-kernel: fkBigNumeralRfl "))
        .unwrap_or_else(|| panic!("no fkBigNumeralRfl line in the log:\n{text}"));
    assert!(line.contains("reference=accept fast=accept"), "{line}");
    let fast_ms: f64 = line
        .split(' ')
        .find_map(|w| w.strip_prefix("fast_ms="))
        .and_then(|v| v.parse().ok())
        .unwrap_or_else(|| panic!("no fast_ms= in {line}"));
    assert!(fast_ms < 2000.0, "{line}");
    assert!(
        text.lines()
            .any(|l| l.starts_with("slean-kernel: fkBigNumeralMod ")
                && l.contains("reference=accept fast=accept")),
        "{text}"
    );
}

/// spec 014 FR15: a natural number literal holding a negative number (lake's
/// tests/challenge-olean-issue) leaves the check to the reference kernel: the fast kernel decides
/// on natural numbers, the reference computes with the runtime's number, sign included. With the
/// fast kernel deciding, the output is the reference's and no disagreement is logged (it rejected
/// the reference's acceptance of `boom`).
#[test]
fn a_negative_natural_number_literal_is_the_references() {
    let Some(lean) = lean() else {
        eprintln!("skipped: no target/slean-toolchain/bin/lean (`cargo xtask slean`)");
        return;
    };
    let reference = expected(NEGATIVE_LITERAL);
    let nbe = run(&lean, NEGATIVE_LITERAL, &[("SLEAN_KERNEL", "nbe".into())]);
    assert!(!nbe.contains("disagreement"), "{nbe}");
    assert_eq!(nbe, reference);
}

/// `file`'s output with the fast kernel deciding, after asserting it is the reference kernel's
/// and logs no disagreement.
fn the_references_output(file: &str) -> Option<String> {
    let lean = lean()?;
    let reference = expected(file);
    let nbe = run(&lean, file, &[("SLEAN_KERNEL", "nbe".into())]);
    assert!(!nbe.contains("disagreement"), "{nbe}");
    assert_eq!(nbe, reference);
    Some(nbe)
}

/// spec 014 FR15 (the kernel soundness audit, Dec 14): two constants whose names differ in a
/// number past 2^64 are two constants: a check whose terms hold such a name is the reference
/// kernel's, as the fast kernel's names hold numbers below 2^64 (it read them as one name).
#[test]
fn a_name_number_past_a_machine_word_is_the_references() {
    let Some(out) = the_references_output(BIG_NAME_NUMBER) else {
        eprintln!("skipped: no target/slean-toolchain/bin/lean (`cargo xtask slean`)");
        return;
    };
    assert!(out.contains("declaration type mismatch, 'bad'"), "{out}");
}

/// spec 014 FR15 (the kernel soundness audit, Dec 14): a mutual block whose member's type names
/// another member is the reference kernel's, which rejects it (`add_mutual` checks every type
/// before any member is visible), and a partial definition that names itself is rejected, as the
/// reference rejects it (`add_definition` checks it as a safe one, alone); the fast kernel
/// accepted both.
#[test]
fn a_mutual_block_and_a_partial_definition_are_the_references() {
    let Some(out) = the_references_output(MUTUAL_BLOCK) else {
        eprintln!("skipped: no target/slean-toolchain/bin/lean (`cargo xtask slean`)");
        return;
    };
    assert!(out.contains("block rejected"), "{out}");
    assert!(out.contains("unknown constant 'loop'"), "{out}");
}

/// spec 014 FR15: unsafe definitions, partial definitions and unsafe or partial mutual blocks are
/// checked by the fast kernel (none is left to the reference: Lean's library has some 3,800, its
/// tests some 8,300), with the reference's outcome.
#[test]
fn unsafe_and_partial_declarations_are_the_fast_kernels() {
    let Some(lean) = lean() else {
        eprintln!("skipped: no target/slean-toolchain/bin/lean (`cargo xtask slean`)");
        return;
    };
    let log = std::env::temp_dir().join(format!(
        "slean-fast-kernel-unsafe-{}.log",
        std::process::id()
    ));
    let _ = std::fs::remove_file(&log);
    let nbe = run(
        &lean,
        UNSAFE_BLOCKS,
        &[("SLEAN_LOG", format!("fast-kernel-all={}", log.display()))],
    );
    let reference = expected(UNSAFE_BLOCKS);
    assert_eq!(nbe, reference);
    assert!(
        nbe.contains("true") && nbe.contains("seven' does not depend"),
        "{nbe}"
    );
    let census = std::fs::read_to_string(&log).unwrap_or_default();
    let _ = std::fs::remove_file(&log);
    for l in census.lines() {
        assert!(!l.contains("unsupported") && !l.contains("reject"), "{l}");
    }
}

/// spec 014 FR15: the inductive blocks the elaborator adds without checking, which Lean's kernel
/// checks and generates the constants of all the same (`add_inductive`), are the fast kernel's
/// (none left to the reference: Lean's library adds some 2,300), with the reference's outcome.
#[test]
fn unchecked_inductive_blocks_are_the_fast_kernels() {
    let Some(lean) = lean() else {
        eprintln!("skipped: no target/slean-toolchain/bin/lean (`cargo xtask slean`)");
        return;
    };
    let log = std::env::temp_dir().join(format!(
        "slean-fast-kernel-unchecked-{}.log",
        std::process::id()
    ));
    let _ = std::fs::remove_file(&log);
    let nbe = run(
        &lean,
        UNCHECKED_INDUCTIVES,
        &[("SLEAN_LOG", format!("fast-kernel-all={}", log.display()))],
    );
    let reference = expected(UNCHECKED_INDUCTIVES);
    assert_eq!(nbe, reference);
    assert!(
        nbe.contains("Color.green") && nbe.contains("Tree.rec_1"),
        "{nbe}"
    );
    let census = std::fs::read_to_string(&log).unwrap_or_default();
    let _ = std::fs::remove_file(&log);
    for l in census.lines() {
        assert!(
            !l.contains("unchecked") && !l.contains("reject") && !l.contains("no answer"),
            "{l}"
        );
    }
}

/// spec 014 FR29: `Kernel.whnf`, `Kernel.isDefEq` and `Kernel.check` in a local context of
/// variables and `let` variables (metadata included) are answered by the fast kernel, with the
/// reference's answers, and ill-typed terms with its exceptions (spec 014 FR31), a variable outside
/// the context included; none left to the reference (the census); held against the reference, no
/// answer differs.
#[test]
fn kernel_queries_are_the_fast_kernels() {
    let Some(lean) = lean() else {
        eprintln!("skipped: no target/slean-toolchain/bin/lean (`cargo xtask slean`)");
        return;
    };
    let tmp = |what: &str| {
        std::env::temp_dir().join(format!(
            "slean-fast-kernel-{what}-{}.log",
            std::process::id()
        ))
    };
    let (census, shadow) = (tmp("queries"), tmp("queries-shadow"));
    let _ = std::fs::remove_file(&census);
    let _ = std::fs::remove_file(&shadow);
    let nbe = run(
        &lean,
        QUERIES,
        &[("SLEAN_LOG", format!("fast-kernel-all={}", census.display()))],
    );
    let reference = expected(QUERIES);
    assert_eq!(nbe, reference);
    assert!(nbe.contains("Nat → Nat") && nbe.contains("true"), "{nbe}");
    let both = run(
        &lean,
        QUERIES,
        &[
            ("SLEAN_DEBUG", "fast-kernel-check".into()),
            ("SLEAN_LOG", format!("fast-kernel={}", shadow.display())),
        ],
    );
    assert_eq!(both, reference);
    let left = std::fs::read_to_string(&census).unwrap_or_default();
    let disagreements = std::fs::read_to_string(&shadow).unwrap_or_default();
    let _ = std::fs::remove_file(&census);
    let _ = std::fs::remove_file(&shadow);
    assert!(disagreements.is_empty(), "{disagreements}");
    let queries: Vec<&str> = left.lines().filter(|l| l.contains("Kernel.")).collect();
    assert!(queries.is_empty(), "{left}");
}

/// spec 014 FR31: the fast kernel's rejections are reported as the reference kernel reports them:
/// each kind of Lean's kernel exception (mismatched declaration, application and `let` types, a
/// projection, a theorem that is not a proposition, a type and a function expected under binders of
/// one name, unknown and declared constants, free variables, an unsafe constant, an undefined
/// universe, an unsafe definition's value, an inductive type, a nested occurrence that is not
/// well-typed, in the local context of the parameters) with the reference's output; none
/// left to the reference (the census), none different from the reference's (held against it).
#[test]
fn rejections_are_reported_as_the_reference_reports_them() {
    let Some(lean) = lean() else {
        eprintln!("skipped: no target/slean-toolchain/bin/lean (`cargo xtask slean`)");
        return;
    };
    let tmp = |what: &str| {
        std::env::temp_dir().join(format!(
            "slean-fast-kernel-{what}-{}.log",
            std::process::id()
        ))
    };
    let (census, shadow) = (tmp("exceptions"), tmp("exceptions-shadow"));
    let _ = std::fs::remove_file(&census);
    let _ = std::fs::remove_file(&shadow);
    let nbe = run(
        &lean,
        EXCEPTIONS,
        &[("SLEAN_LOG", format!("fast-kernel-all={}", census.display()))],
    );
    let reference = expected(EXCEPTIONS);
    assert_eq!(nbe, reference);
    assert!(
        nbe.contains("function expected") && nbe.contains("invalid return type"),
        "{nbe}"
    );
    let both = run(
        &lean,
        EXCEPTIONS,
        &[
            ("SLEAN_DEBUG", "fast-kernel-check".into()),
            ("SLEAN_LOG", format!("fast-kernel={}", shadow.display())),
        ],
    );
    assert_eq!(both, reference);
    let left = std::fs::read_to_string(&census).unwrap_or_default();
    let differences = std::fs::read_to_string(&shadow).unwrap_or_default();
    let _ = std::fs::remove_file(&census);
    let _ = std::fs::remove_file(&shadow);
    assert!(differences.is_empty(), "{differences}");
    assert!(!left.contains(" reject ("), "{left}");
}

/// spec 014 FR15 (the kernel soundness audit, Dec 14): the fast kernel keeps the imported
/// constants it decoded for the environments of the same imports only: a declaration added to
/// `mkEmptyEnvironment`'s is checked against its constants (it has no `Nat`), not this file's.
#[test]
fn an_environment_of_other_imports_starts_afresh() {
    let Some(out) = the_references_output(OTHER_IMPORTS) else {
        eprintln!("skipped: no target/slean-toolchain/bin/lean (`cargo xtask slean`)");
        return;
    };
    assert!(out.contains("rejected"), "{out}");
    assert!(!out.contains("accepted"), "{out}");
}

/// spec 014 FR15 (the kernel soundness audit, Dec 14; Lean v4.36.0's `type_checker.cpp` has it
/// too): `Bool.true` is the constant of no universe levels. An export that declares a
/// `Bool.true.{u}` does not prove `Bool.true.{1}` by `Bool.true.mk.{0}`: a kernel whose shortcut
/// for proofs by reflection compared the names alone (as the reference kernel's did) takes
/// `Bool.true.{0}` for `Bool.true.{1}`, which proves `False`; leanchecker's kernel refuses it.
#[test]
fn a_bool_true_with_levels_is_not_bool_true() {
    let Some(lean) = lean() else {
        eprintln!("skipped: no target/slean-toolchain/bin/lean (`cargo xtask slean`)");
        return;
    };
    let checker = lean.with_file_name("leanchecker");
    let bin = lean.parent().expect("the toolchain's bin").to_path_buf();
    let path = std::env::join_paths(std::iter::once(bin).chain(std::env::split_paths(
        &std::env::var_os("PATH").unwrap_or_default(),
    )))
    .expect("a PATH");
    let out = Command::new(&checker)
        .arg("--from-export")
        .arg(data("kernel_bool_true_levels.ndjson"))
        .env("PATH", path)
        .output()
        .expect("run leanchecker");
    let text =
        String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success(), "{text}");
    assert!(!text.contains("accepts the solution"), "{text}");
}

/// spec 014 FR20: a declaration of the anonymous name (one the parser recovered without its
/// name, which Lean's kernel declares) and a declaration that names it are the fast kernel's,
/// under the name it gives that constant (its own placeholder is the constant of the anonymous
/// name, which never resolves), with the reference's output; a constant of Lean's with that name
/// is the reference's.
#[test]
fn a_declaration_of_the_anonymous_name_is_the_fast_kernels() {
    let Some(lean) = lean() else {
        eprintln!("skipped: no target/slean-toolchain/bin/lean (`cargo xtask slean`)");
        return;
    };
    let log = std::env::temp_dir().join(format!(
        "slean-fast-kernel-anonymous-{}.log",
        std::process::id()
    ));
    let _ = std::fs::remove_file(&log);
    let nbe = run(
        &lean,
        ANONYMOUS_NAME,
        &[("SLEAN_LOG", format!("fast-kernel-all={}", log.display()))],
    );
    let reference = expected(ANONYMOUS_NAME);
    assert_eq!(nbe, reference);
    assert!(nbe.contains("expected identifier"), "{nbe}");
    for n in ["after_the_anonymous_one", "names_the_anonymous_one"] {
        let line = format!("'{n}' does not depend on any axioms");
        assert!(nbe.contains(&line), "{nbe}");
    }
    let census = std::fs::read_to_string(&log).unwrap_or_default();
    let _ = std::fs::remove_file(&log);
    let left: Vec<&str> = census
        .lines()
        .filter(|l| !l.contains("mkCasesOn"))
        .collect();
    assert!(
        left.iter()
            .all(|l| l.contains("the name the fast kernel gives")),
        "{census}"
    );
    assert_eq!(left.len(), 2, "{census}");
}

/// spec 014 FR15 (the kernel soundness audit, Dec 14): a literal from 2^63 to 2^64 (a big number
/// object in Lean) is the store's small literal, the term the kernel's arithmetic makes: the
/// fast kernel accepts what the reference does, with no disagreement.
#[test]
fn literals_below_two_to_the_sixty_four_are_small() {
    let Some(out) = the_references_output(WORD_LITERALS) else {
        eprintln!("skipped: no target/slean-toolchain/bin/lean (`cargo xtask slean`)");
        return;
    };
    assert!(!out.contains("error"), "{out}");
}

/// spec 014 FR15: the constants a check loads come without their definitions' values, which the
/// fast kernel asks the loader for when it unfolds one: a theorem that unfolds a definition of the
/// file asks for its value, one that needs only another's type asks for none, and both kernels
/// accept both.
#[test]
fn a_definition_value_is_decoded_when_a_check_unfolds_it() {
    let Some(lean) = lean() else {
        eprintln!("skipped: no target/slean-toolchain/bin/lean (`cargo xtask slean`)");
        return;
    };
    let log = std::env::temp_dir().join(format!(
        "slean-fast-kernel-values-{}.log",
        std::process::id()
    ));
    let _ = std::fs::remove_file(&log);
    let out = run(
        &lean,
        LAZY_VALUES,
        &[
            ("SLEAN_DEBUG", "fast-kernel-check".into()),
            (
                "SLEAN_LOG",
                format!("fast-kernel={0},fast-kernel-all={0}", log.display()),
            ),
        ],
    );
    let text = std::fs::read_to_string(&log).unwrap_or_else(|e| panic!("the log: {e}\n{out}"));
    let _ = std::fs::remove_file(&log);
    assert!(out.trim().is_empty(), "{out}");
    let values = |name: &str| -> usize {
        let line = text
            .lines()
            .find(|l| l.starts_with(&format!("slean-kernel: {name} ")))
            .unwrap_or_else(|| panic!("no {name} line in the log:\n{text}"));
        assert!(line.contains("reference=accept fast=accept"), "{line}");
        line.split(' ')
            .find_map(|w| w.strip_prefix("values="))
            .and_then(|v| v.parse().ok())
            .unwrap_or_else(|| panic!("no values= in {line}"))
    };
    assert!(values("fkUnfolds") >= 1, "{text}");
    assert_eq!(values("fkTypeOnly"), 0, "{text}");
}

/// spec 014 FR15: a check decodes its declaration's own terms into its checker's overlay, where
/// they go with the check: two theorems whose statements are lists of 1,500 different numerals
/// (some 4,500 expressions each) leave their thread's store with the constants they loaded only
/// (it held each theorem's list too, for the rest of the process).
#[test]
fn a_checks_own_terms_go_with_it() {
    let Some(lean) = lean() else {
        eprintln!("skipped: no target/slean-toolchain/bin/lean (`cargo xtask slean`)");
        return;
    };
    let log =
        std::env::temp_dir().join(format!("slean-fast-kernel-own-{}.log", std::process::id()));
    let _ = std::fs::remove_file(&log);
    let out = run(
        &lean,
        OWN_TERMS,
        &[
            ("SLEAN_DEBUG", "fast-kernel-check".into()),
            (
                "SLEAN_LOG",
                format!("fast-kernel={0},fast-kernel-all={0}", log.display()),
            ),
        ],
    );
    let text = std::fs::read_to_string(&log).unwrap_or_else(|e| panic!("the log: {e}\n{out}"));
    let _ = std::fs::remove_file(&log);
    assert!(out.trim().is_empty(), "{out}");
    for name in ["fkOwn1", "fkOwn2"] {
        let line = text
            .lines()
            .find(|l| l.starts_with(&format!("slean-kernel: {name} ")))
            .unwrap_or_else(|| panic!("no {name} line in the log:\n{text}"));
        assert!(line.contains("reference=accept fast=accept"), "{line}");
        let store: usize = line
            .split(' ')
            .find_map(|w| w.strip_prefix("store="))
            .and_then(|v| v.parse().ok())
            .unwrap_or_else(|| panic!("no store= in {line}"));
        // The constants a check of `[…].length = 1500` loads take one or two blocks of 1,024
        // expressions; the statement's list alone would take five.
        assert!(store <= 2048, "{line}");
    }
}

fn data(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/data")
        .join(name)
}

/// `lean`'s output on the test file, with `env` set.
/// The output Lean's test suite expects of its test at `path`: its `.expected.out`, else none.
fn lean_test_expected(path: &std::path::Path) -> String {
    let mut p = path.as_os_str().to_owned();
    p.push(".expected.out");
    std::fs::read_to_string(p).unwrap_or_default()
}

/// Lean's own output on the test file `file`: `<stem>.expected` beside it, stock Lean v4.36.0's, run
/// as [`run`] runs slean (from the file's directory, on its name), with the test's environment.
fn expected(file: &str) -> String {
    let p = data(file).with_extension("expected");
    std::fs::read_to_string(&p).unwrap_or_else(|e| panic!("{}: {e}", p.display()))
}

fn run(lean: &PathBuf, file: &str, env: &[(&str, String)]) -> String {
    run_path(lean, &data(file), env)
}

/// `lean`'s output on the file at `path`, with `env` set, run from the file's directory on its name
/// (so its messages name the file as Lean's expected outputs do).
fn run_path(lean: &PathBuf, path: &std::path::Path, env: &[(&str, String)]) -> String {
    let mut c = Command::new(lean);
    if let (Some(dir), Some(name)) = (path.parent(), path.file_name()) {
        c.current_dir(dir).arg(name);
    } else {
        c.arg(path);
    }
    for (k, v) in env {
        c.env(k, v);
    }
    let out = c.output().expect("run lean");
    String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr)
}

/// spec 014 FR15: a mutual block that declares a name twice is the reference kernel's to reject
/// (`add_mutual`'s duplicate check, with its message): with the fast kernel deciding, Lean's test
/// gives the reference's output (it was accepted, and Lean's `AsyncConsts.add` panicked on the
/// duplicate). Skipped when Lean's sources are not in `target/lean4`.
#[test]
fn a_block_that_declares_a_name_twice_is_the_references() {
    let Some(lean) = lean() else {
        eprintln!("skipped: no target/slean-toolchain/bin/lean (`cargo xtask slean`)");
        return;
    };
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../target/lean4/tests/elab/kernelMutualDupName.lean");
    if !path.exists() {
        eprintln!("skipped: no {}", path.display());
        return;
    }
    let reference = lean_test_expected(&path);
    // Every `#guard_msgs` of the test passes: nothing is printed.
    assert!(reference.trim().is_empty(), "{reference}");
    let nbe = run_path(&lean, &path, &[("SLEAN_KERNEL", "nbe".into())]);
    assert_eq!(nbe, reference);
}

/// spec 014 FR15: with the fast kernel deciding, no declaration of Lean's tests that build
/// structures over a file's own classes and projections is rejected where the reference accepts
/// it, with speculative checks and without (post-merge cycle 105: an inductive block, closed over
/// constants earlier checks had decoded one level deep, was rejected for an unknown `Quiver` and
/// an unknown `RingHom.toFun`). Skipped when Lean's sources are not in `target/lean4`.
#[test]
fn structures_over_the_files_own_constants_are_not_rejected() {
    let Some(lean) = lean() else {
        eprintln!("skipped: no target/slean-toolchain/bin/lean (`cargo xtask slean`)");
        return;
    };
    let tests = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../target/lean4/tests/elab");
    for file in [
        "6123_cat_adjunction.lean",
        "projWithNestedIrrelevantFields.lean",
    ] {
        let path = tests.join(file);
        if !path.exists() {
            eprintln!("skipped: no {}", path.display());
            continue;
        }
        let reference = lean_test_expected(&path);
        for par in ["1", "0"] {
            let log = std::env::temp_dir().join(format!(
                "slean-fast-kernel-structures-{}-{par}.log",
                std::process::id()
            ));
            let _ = std::fs::remove_file(&log);
            let out = run_path(
                &lean,
                &path,
                &[
                    ("SLEAN_KERNEL", "nbe".into()),
                    (
                        "SLEAN_OFF",
                        if par == "0" { "par-kernel" } else { "" }.into(),
                    ),
                    (
                        "SLEAN_LOG",
                        format!("fast-kernel={0},fast-kernel-all={0}", log.display()),
                    ),
                ],
            );
            let text = std::fs::read_to_string(&log).unwrap_or_default();
            let _ = std::fs::remove_file(&log);
            assert!(
                !text.contains("disagreement"),
                "{file}, speculation {par}:\n{text}"
            );
            assert_eq!(out, reference, "{file}, speculation {par}");
        }
    }
}

/// The positions (`line:column`) of the kernel's rejections in `lean`'s output.
fn kernel_errors(out: &str) -> Vec<String> {
    out.lines()
        .filter(|l| l.contains(": error: (kernel)"))
        .filter_map(|l| {
            let rest = l.split(".lean:").nth(1)?;
            let mut it = rest.split(':');
            Some(format!("{}:{}", it.next()?, it.next()?))
        })
        .collect()
}

/// spec 014 FR15: with `SLEAN_DEBUG=fast-kernel-check`, the fast kernel checks the declarations the
/// elaborator adds beside the reference and agrees with it on each (accepted and rejected ones
/// alike), logging no disagreement, no panic and no inductive block whose generated constants
/// differ from the reference's (binder names included: `FkList`'s are hygienic); with
/// `SLEAN_KERNEL=nbe` and by default, its verdicts are the elaborator's (the output the reference
/// kernel's, `SLEAN_KERNEL=ref`, messages included), inductive blocks added with the
/// constants it generates: the same declarations are rejected as with the reference kernel.
#[test]
fn the_fast_kernel_checks_add_decl() {
    let Some(lean) = lean() else {
        eprintln!("skipped: no target/slean-toolchain/bin/lean (`cargo xtask slean`)");
        return;
    };
    let log = std::env::temp_dir().join(format!("slean-fast-kernel-{}.log", std::process::id()));
    let _ = std::fs::remove_file(&log);
    let shadow = run(
        &lean,
        ADD_DECL,
        &[
            ("SLEAN_DEBUG", "fast-kernel-check".into()),
            (
                "SLEAN_LOG",
                format!("fast-kernel={0},fast-kernel-all={0}", log.display()),
            ),
        ],
    );
    let text = std::fs::read_to_string(&log).expect("the log");
    let _ = std::fs::remove_file(&log);
    assert!(
        !text.contains("disagreement")
            && !text.contains("panic")
            && !text.contains("inductive mismatch"),
        "{text}"
    );
    for line in [
        "slean-kernel: fkDouble reference=accept fast=accept",
        "slean-kernel: fkDouble_two reference=accept fast=accept",
        "slean-kernel: FkTree reference=accept fast=accept",
        "slean-kernel: FkTree.size reference=accept fast=accept",
        "slean-kernel: fkPair_eta reference=accept fast=accept",
        "slean-kernel: FkList reference=accept fast=accept",
        "slean-kernel: FkList.len reference=accept fast=accept",
        "slean-kernel: fkGoodThm reference=accept fast=accept",
        "slean-kernel: fkBadThm reference=reject fast=reject",
        "slean-kernel: fkBadDef reference=reject fast=reject",
        "slean-kernel: fkUnknown reference=reject fast=reject",
    ] {
        assert!(text.contains(line), "no `{line}` in the log:\n{text}");
    }
    let ref_out = expected(ADD_DECL);
    let reference = kernel_errors(&ref_out);
    assert_eq!(
        reference.len(),
        4,
        "the reference's rejections: {reference:?}"
    );
    assert_eq!(
        kernel_errors(&shadow),
        reference,
        "the shadow check changed the output"
    );
    let nbe = run(&lean, ADD_DECL, &[("SLEAN_KERNEL", "nbe".into())]);
    assert_eq!(kernel_errors(&nbe), reference, "{nbe}");
    // The default is the fast kernel, and its output, messages included, the reference's.
    assert_eq!(
        run(&lean, ADD_DECL, &[]),
        ref_out,
        "the default kernel's output"
    );
}

/// spec 014 FR15: a check decodes the constants it needs when it first needs one, not the ones
/// their values name. Checking `Nat.gcd 4 6 = Nat.gcd 4 6` by `rfl` loads a few constants, and
/// the thread's store then holds little more than those slean-kernel builds terms with: decoding
/// `Nat.gcd`'s value, transitively, reaches well-founded recursion and `Nat.mod`'s.
#[test]
fn a_check_loads_only_the_constants_it_needs() {
    let Some(lean) = lean() else {
        eprintln!("skipped: no target/slean-toolchain/bin/lean (`cargo xtask slean`)");
        return;
    };
    let log =
        std::env::temp_dir().join(format!("slean-fast-kernel-lazy-{}.log", std::process::id()));
    let _ = std::fs::remove_file(&log);
    let out = run(
        &lean,
        LAZY,
        &[
            ("SLEAN_DEBUG", "fast-kernel-check".into()),
            (
                "SLEAN_LOG",
                format!("fast-kernel={0},fast-kernel-all={0}", log.display()),
            ),
        ],
    );
    let text = std::fs::read_to_string(&log).expect("the log");
    let _ = std::fs::remove_file(&log);
    assert!(out.trim().is_empty(), "{out}");
    let line = text
        .lines()
        .find(|l| l.starts_with("slean-kernel: fkLazy "))
        .unwrap_or_else(|| panic!("no fkLazy line in the log:\n{text}"));
    assert!(line.contains("reference=accept fast=accept"), "{line}");
    let field = |key: &str| -> usize {
        line.split(' ')
            .find_map(|w| w.strip_prefix(key))
            .and_then(|v| v.parse().ok())
            .unwrap_or_else(|| panic!("no {key} in {line}"))
    };
    let (loaded, held) = (field("loaded="), field("held="));
    // Besides the few the check needs, the built-ins whose shapes a literal's check reads (spec
    // 014 FR20: `Nat`, its constructors and operations, `Bool`, `String`, `Char`, `List`: 27
    // names), loaded once.
    assert!((1..=12 + 27).contains(&loaded), "{line}");
    assert!(held <= 40, "{line}");
}

/// spec 014 FR15: the quotient package. With `SLEAN_DEBUG=fast-kernel-check`, the four constants the
/// fast kernel declares for `init_quot` are the reference kernel's exactly (no inductive mismatch
/// logged); with `SLEAN_KERNEL=nbe`, they are the ones added, and declarations that use them
/// (including the reduction of `Quot.lift` on `Quot.mk`) are accepted.
#[test]
fn the_fast_kernel_declares_the_quotient_package() {
    let Some(lean) = lean() else {
        eprintln!("skipped: no target/slean-toolchain/bin/lean (`cargo xtask slean`)");
        return;
    };
    let log =
        std::env::temp_dir().join(format!("slean-fast-kernel-quot-{}.log", std::process::id()));
    let _ = std::fs::remove_file(&log);
    let shadow = run(
        &lean,
        QUOT,
        &[
            ("SLEAN_DEBUG", "fast-kernel-check".into()),
            (
                "SLEAN_LOG",
                format!("fast-kernel={0},fast-kernel-all={0}", log.display()),
            ),
        ],
    );
    let text = std::fs::read_to_string(&log).expect("the log");
    let _ = std::fs::remove_file(&log);
    assert!(
        !text.contains("disagreement")
            && !text.contains("panic")
            && !text.contains("inductive mismatch"),
        "{text}"
    );
    for line in [
        "slean-kernel: Quot reference=accept fast=accept",
        "slean-kernel: fkInd reference=accept fast=accept",
        "slean-kernel: fkLift reference=accept fast=accept",
    ] {
        assert!(text.contains(line), "no `{line}` in the log:\n{text}");
    }
    assert!(!shadow.contains("error"), "{shadow}");
    let nbe = run(&lean, QUOT, &[("SLEAN_KERNEL", "nbe".into())]);
    assert!(!nbe.contains("error"), "{nbe}");
}

/// spec 014 FR15: the fast kernel's decoding cache holds Lean objects across declarations;
/// once the imports' regions are freed (`Environment.freeRegions`, which leanchecker runs
/// between modules) none of them is touched again. `SLEAN_KERNEL=nbe leanchecker Init` crashed
/// in the cache's drop (a release read an object in an unmapped region).
#[test]
fn the_fast_kernel_forgets_freed_regions() {
    let Some(lean) = lean() else {
        eprintln!("skipped: no target/slean-toolchain/bin/lean (`cargo xtask slean`)");
        return;
    };
    let checker = lean.with_file_name("leanchecker");
    if !checker.exists() {
        eprintln!("skipped: no target/slean-toolchain/bin/leanchecker");
        return;
    }
    for module in ["Init.Prelude", "Init.Core"] {
        let out = Command::new(&checker)
            .arg(module)
            .env("SLEAN_KERNEL", "nbe")
            .output()
            .expect("run leanchecker");
        assert!(
            out.status.success(),
            "leanchecker {module}: {:?}\n{}{}",
            out.status,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }
}

/// spec 014 FR31: a rejection whose report runs past the scope's heartbeat limit, counted as Lean's
/// kernel counts its heartbeats, is a deterministic timeout, and one within it a type mismatch,
/// both reported as the reference reports them (none left to it); so is an inductive block
/// whose check runs past the limit.
#[test]
fn a_report_past_the_heartbeat_limit_is_a_deterministic_timeout() {
    let Some(lean) = lean() else {
        eprintln!("skipped: no target/slean-toolchain/bin/lean (`cargo xtask slean`)");
        return;
    };
    let log = std::env::temp_dir().join(format!(
        "slean-fast-kernel-heartbeats-{}.log",
        std::process::id()
    ));
    let _ = std::fs::remove_file(&log);
    let nbe = run(
        &lean,
        HEARTBEATS,
        &[("SLEAN_LOG", format!("fast-kernel-all={}", log.display()))],
    );
    let reference = expected(HEARTBEATS);
    assert_eq!(nbe, reference);
    assert!(nbe.contains("(kernel) deterministic timeout"), "{nbe}");
    assert!(nbe.contains("'fib_small' has type"), "{nbe}");
    let census = std::fs::read_to_string(&log).unwrap_or_default();
    let _ = std::fs::remove_file(&log);
    for l in census.lines() {
        assert!(
            !l.contains("fib_") && !l.contains("reference: T "),
            "{census}"
        );
    }
}

/// spec 014 FR15: under `diagnostics`, a declaration is checked by slean-kernel's reference port,
/// which counts its unfoldings as Lean's kernel counts them (the counts of Lean's tests/elab/ack
/// and structuralNamedF), and a rejection is reported as Lean's: the reference's output, and none
/// of these declarations left to it.
#[test]
fn diagnostics_count_unfoldings_as_lean_does() {
    let Some(lean) = lean() else {
        eprintln!("skipped: no target/slean-toolchain/bin/lean (`cargo xtask slean`)");
        return;
    };
    let log = std::env::temp_dir().join(format!(
        "slean-fast-kernel-diagnostics-{}.log",
        std::process::id()
    ));
    let _ = std::fs::remove_file(&log);
    let nbe = run(
        &lean,
        DIAGNOSTICS,
        &[("SLEAN_LOG", format!("fast-kernel-all={}", log.display()))],
    );
    // The kernel's counters and messages, as Lean prints them (its elaborator's `[reduction]`
    // counters are slean-meta's).
    let kernel = |s: &str| -> Vec<String> {
        s.lines()
            .filter(|l| !l.contains("[reduction]"))
            .map(str::to_string)
            .collect()
    };
    assert_eq!(kernel(&nbe), kernel(&expected(DIAGNOSTICS)), "{nbe}");
    for line in [
        "[kernel] OfNat.ofNat ↦ 86",
        "[kernel] Nat.rec ↦ 80",
        "[kernel] fib._f ↦ 39",
        "'fib_bad' has type",
    ] {
        assert!(nbe.contains(line), "{nbe}");
    }
    let census = std::fs::read_to_string(&log).unwrap_or_default();
    let _ = std::fs::remove_file(&log);
    for l in census.lines() {
        assert!(!l.contains("diagnostics"), "{census}");
    }
}

/// spec 014 FR15, FR29: a projection index from 2^32 - 1 on (past what Lean v4.36's kernel takes,
/// and past any structure's fields) is an invalid projection, as the reference reports it: the
/// queries and the declaration are the fast kernel's, but a reduction that makes a new such
/// projection, which is given back only as the term it was decoded from, is the reference's.
#[test]
fn projection_indices_past_32_bits_are_invalid_projections() {
    let Some(lean) = lean() else {
        eprintln!("skipped: no target/slean-toolchain/bin/lean (`cargo xtask slean`)");
        return;
    };
    let log = std::env::temp_dir().join(format!(
        "slean-fast-kernel-big-projections-{}.log",
        std::process::id()
    ));
    let _ = std::fs::remove_file(&log);
    let nbe = run(
        &lean,
        BIG_PROJECTIONS,
        &[("SLEAN_LOG", format!("fast-kernel-all={}", log.display()))],
    );
    let reference = expected(BIG_PROJECTIONS);
    assert_eq!(nbe, reference);
    assert!(nbe.contains("(P.mk 7 9).4294967297"), "{nbe}");
    let census = std::fs::read_to_string(&log).unwrap_or_default();
    let _ = std::fs::remove_file(&log);
    let left: Vec<&str> = census
        .lines()
        .filter(|l| !l.contains("mkCasesOn"))
        .collect();
    assert!(
        left.iter()
            .all(|l| l.contains("Kernel.whnf a term not given back")),
        "{census}"
    );
    assert_eq!(left.len(), 3, "{census}");
}

/// spec 014 FR31: an inductive block's rejection holds Lean's kernel's environment at the
/// rejection, with the block's types (and its auxiliary types for a nested occurrence) declared,
/// so the names it prints resolve there: `E2` and `E3` print shortened inside their namespace, as
/// with the reference (Aeneas' Data/ListN.lean printed the full name).
#[test]
fn an_inductive_blocks_rejection_holds_its_declared_types() {
    let Some(lean) = lean() else {
        eprintln!("skipped: no target/slean-toolchain/bin/lean (`cargo xtask slean`)");
        return;
    };
    let log = std::env::temp_dir().join(format!(
        "slean-fast-kernel-exception-env-{}.log",
        std::process::id()
    ));
    let _ = std::fs::remove_file(&log);
    let nbe = run(
        &lean,
        EXCEPTION_ENV,
        &[("SLEAN_LOG", format!("fast-kernel-all={}", log.display()))],
    );
    let reference = expected(EXCEPTION_ENV);
    assert_eq!(nbe, reference);
    assert!(nbe.contains("Nat.succ (E2 → Nat)"), "{nbe}");
    assert!(nbe.contains("Nat.succ (E3 → Nat)"), "{nbe}");
    let census = std::fs::read_to_string(&log).unwrap_or_default();
    let _ = std::fs::remove_file(&log);
    for l in census.lines() {
        assert!(!l.contains("reject"), "{census}");
    }
}

/// spec 014 FR29, FR31: with LEAN_NAT_MAX_SIZE=16, the numerals a `Kernel.whnf` computes are
/// bounded as Lean's kernel bounds them, refused with its messages, and a numeral past a machine
/// word is given back: the reference's output, and no query left to it.
#[test]
fn numerals_are_bounded_as_lean_bounds_them() {
    let Some(lean) = lean() else {
        eprintln!("skipped: no target/slean-toolchain/bin/lean (`cargo xtask slean`)");
        return;
    };
    let log = std::env::temp_dir().join(format!(
        "slean-fast-kernel-nat-size-{}.log",
        std::process::id()
    ));
    let _ = std::fs::remove_file(&log);
    let nbe = run(
        &lean,
        NAT_SIZE,
        &[
            ("LEAN_NAT_MAX_SIZE", "16".into()),
            ("SLEAN_LOG", format!("fast-kernel-all={}", log.display())),
        ],
    );
    let reference = expected(NAT_SIZE);
    assert_eq!(nbe, reference);
    for line in [
        "18446744073709551616",
        "refused a `Nat` numeral because its size exceeds the maximum",
        "refused to evaluate `Nat.pow` because the result would exceed",
        "does not fit in a 32-bit unsigned integer",
    ] {
        assert!(nbe.contains(line), "{nbe}");
    }
    let census = std::fs::read_to_string(&log).unwrap_or_default();
    let _ = std::fs::remove_file(&log);
    for l in census.lines() {
        assert!(!l.contains("Kernel."), "{census}");
    }
}

/// spec 014 FR15, FR31: a declaration nested near Lean's kernel's recursion limit is checked by
/// slean-kernel's reference port, which counts its recursion depth as Lean's kernel does:
/// `deepRecursion` past the limit, accepted within it, as the reference does (none left to it).
#[test]
fn a_declaration_near_the_recursion_limit_is_the_ports() {
    let Some(lean) = lean() else {
        eprintln!("skipped: no target/slean-toolchain/bin/lean (`cargo xtask slean`)");
        return;
    };
    let log = std::env::temp_dir().join(format!(
        "slean-fast-kernel-depth-{}.log",
        std::process::id()
    ));
    let _ = std::fs::remove_file(&log);
    let nbe = run(
        &lean,
        DEPTH,
        &[("SLEAN_LOG", format!("fast-kernel-all={}", log.display()))],
    );
    let reference = expected(DEPTH);
    assert_eq!(nbe, reference);
    assert!(nbe.contains("(kernel) deep recursion detected"), "{nbe}");
    assert!(
        nbe.contains("'deepEnough' does not depend on any axioms"),
        "{nbe}"
    );
    let census = std::fs::read_to_string(&log).unwrap_or_default();
    let _ = std::fs::remove_file(&log);
    for l in census.lines() {
        assert!(
            !l.contains("tooDeep") && !l.contains("deepEnough"),
            "{census}"
        );
    }
}
