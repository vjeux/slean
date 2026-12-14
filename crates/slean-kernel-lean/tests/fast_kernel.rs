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

fn data(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/data")
        .join(name)
}

/// `lean`'s output on the test file, with `env` set.
fn run(lean: &PathBuf, file: &str, env: &[(&str, String)]) -> String {
    let mut c = Command::new(lean);
    c.arg(data(file));
    for (k, v) in env {
        c.env(k, v);
    }
    let out = c.output().expect("run lean");
    String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr)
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

/// spec 014 FR15: with `SLEAN_FAST_KERNEL_CHECK=1`, the fast kernel checks the declarations the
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
            ("SLEAN_FAST_KERNEL_CHECK", "1".into()),
            ("SLEAN_FAST_KERNEL_LOG_ALL", "1".into()),
            ("SLEAN_FAST_KERNEL_LOG", log.display().to_string()),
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
    let ref_out = run(&lean, ADD_DECL, &[("SLEAN_KERNEL", "ref".into())]);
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
    // The default hands no check of this file to the fast kernel (each is far within the
    // reference's handoff budget), and its output, messages included, is the reference's.
    assert_eq!(
        run(&lean, ADD_DECL, &[]),
        ref_out,
        "the default kernel's output"
    );
    // spec 014 FR15 (`SLEAN_KERNEL=auto`): with no handoff budget, every check goes to the fast
    // kernel past the reference's first tick, and the output is still the reference's.
    let hlog = std::env::temp_dir().join(format!(
        "slean-fast-kernel-handoff-{}.log",
        std::process::id()
    ));
    let _ = std::fs::remove_file(&hlog);
    let handoff = run(
        &lean,
        ADD_DECL,
        &[
            ("SLEAN_KERNEL", "auto".into()),
            ("SLEAN_KERNEL_HANDOFF", "0".into()),
            ("SLEAN_PAR_KERNEL", "0".into()),
            ("SLEAN_FAST_KERNEL_LOG_ALL", "1".into()),
            ("SLEAN_FAST_KERNEL_LOG", hlog.display().to_string()),
        ],
    );
    let text = std::fs::read_to_string(&hlog).unwrap_or_default();
    let _ = std::fs::remove_file(&hlog);
    assert_eq!(handoff, ref_out, "the output after handoffs");
    for name in ["fkDouble_two", "fkGoodThm", "fkBadThm"] {
        let line = format!("slean-kernel handoff: {name}");
        assert!(text.contains(&line), "no `{line}` in the log:\n{text}");
    }
    assert!(!text.contains("disagreement"), "{text}");
}

/// spec 014 FR15: the quotient package. With `SLEAN_FAST_KERNEL_CHECK=1`, the four constants the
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
            ("SLEAN_FAST_KERNEL_CHECK", "1".into()),
            ("SLEAN_FAST_KERNEL_LOG_ALL", "1".into()),
            ("SLEAN_FAST_KERNEL_LOG", log.display().to_string()),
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
