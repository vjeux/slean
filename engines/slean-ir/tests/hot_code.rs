//! What the just-in-time compiler compiles while a program runs, and when, by its log (`SLEAN_LOG=jit`): programs of
//! tests/lean/adversarial/ir, run by slean's own `lean`. `oracle slean-tests` holds what they print against stock Lean.

use std::path::{Path, PathBuf};

/// A run of `tests/lean/adversarial/ir/<name>.lean`: the output, the log, and where the process wrote its perf map.
struct Run {
    said: String,
    log: String,
    map: PathBuf,
}

/// Runs the program `name`, whose file ends with `#eval main`, with `SLEAN_TUNE=<tune>` and the variables `env`. `None` where slean's toolchain isn't
/// built and a test may do without it.
fn run(name: &str, tune: &str, env: &[(&str, &str)]) -> Option<Run> {
    let toolchain = slean_test_env::slean_toolchain()?;
    let programs = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/adversarial/ir");
    static RUNS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let nth = RUNS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let log = std::env::temp_dir().join(format!("slean-ir-hot-{}-{nth}.log", std::process::id()));
    let child = slean_test_env::slean_tool(&toolchain, "lean")
        .arg(programs.join(format!("{name}.lean")))
        .env("SLEAN_TUNE", tune)
        .env("SLEAN_LOG", format!("jit={}", log.display()))
        .envs(env.iter().copied())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    let map = PathBuf::from(format!("/tmp/perf-{}.map", child.id()));
    let out = child.wait_with_output().unwrap();
    let said = String::from_utf8_lossy(&out.stdout).into_owned();
    let text = std::fs::read_to_string(&log).unwrap_or_default();
    let _ = std::fs::remove_file(&log);
    let failed = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{name}: {said}{failed}\n{text}");
    Some(Run {
        said,
        log: text,
        map,
    })
}

impl Run {
    /// The line of the log for the batch compiled because `f` got hot, and which one it is.
    fn batch_of(&self, f: &str) -> (usize, &str) {
        let of_it = |l: &str| l.starts_with(&format!("slean-ir jit: {f} ("));
        let line = self.log.lines().enumerate().find(|(_, l)| of_it(l));
        line.unwrap_or_else(|| panic!("no batch for {f}:\n{}", self.log))
    }
}

/// spec 015 FR10: a batch has the hot function and those of its callees that ran: `f` is compiled alone, since it never
/// called `g` before it got hot, and `g` later in a batch of its own.
#[test]
fn a_batch_has_only_what_ran() {
    let Some(r) = run("cold_callee", "jit-threshold=64", &[]) else {
        return;
    };
    assert_eq!(r.said, "1290240\n");
    let (f, g) = (r.batch_of("f"), r.batch_of("g"));
    assert!(f.0 < g.0, "f is compiled before g:\n{}", r.log);
    for (_, line) in [f, g] {
        assert!(line.ends_with(" 1 functions)"), "{line}");
    }
}

/// spec 015 FR130: code compiled just in time has fields go over, too, compiled quickly or thoroughly at once, in every function that the check of ownership is asked about, and
/// the program says what it says where the interpreter runs all of it. (That this is what official Lean says, `oracle slean-tests` asks.)
#[test]
fn fields_change_hands_just_in_time() {
    const NAME: &str = "fields_change_hands";
    let Some(by_interpreter) = run(NAME, "", &[("SLEAN_JIT", "0")]) else {
        return;
    };
    for tune in ["jit-threshold=1", "jit-threshold=1,jit-tier2=0"] {
        let r = run(NAME, tune, &[]).expect("the toolchain");
        assert_eq!(r.said, by_interpreter.said, "{tune}");
        for f in [
            "both",
            "crossed",
            "oneThrice",
            "ofMany",
            "withFunction",
            "deeper",
        ] {
            let of = format!("hands: {f}: ");
            assert!(
                r.log.lines().any(|l| l.starts_with(&of)),
                "{tune}: {f}\n{}",
                r.log
            );
        }
        assert!(!r.log.contains("refused"), "{tune}\n{}", r.log);
    }
}

/// spec 015 FR12: loop iterations count as runs: `loop`, called once, is compiled at the threshold that slean has
/// anyway, while it runs, and ends in its native code.
#[test]
fn a_loop_is_compiled_while_it_runs() {
    let Some(r) = run("hot_loop", "jit-threshold=1024", &[]) else {
        return;
    };
    assert_eq!(r.said, "29998\n");
    r.batch_of("loop");
}

/// spec 015 FR35: under `SLEAN_DEBUG=perf-map` the process lists the code compiled for `loop` in its perf map.
#[test]
fn compiled_code_is_in_the_perf_map() {
    let Some(r) = run(
        "hot_loop",
        "jit-threshold=64",
        &[("SLEAN_DEBUG", "perf-map")],
    ) else {
        return;
    };
    let map = std::fs::read_to_string(&r.map).unwrap();
    let _ = std::fs::remove_file(&r.map);
    // `<start> <size> [jit<tier>] <function>`, the numbers in hexadecimal
    let lists_loop = map.lines().any(|l| {
        let number = |s: &str| u64::from_str_radix(s, 16).is_ok_and(|n| n > 0);
        let mut parts = l.splitn(3, ' ');
        parts.next().is_some_and(number)
            && parts.next().is_some_and(number)
            && matches!(parts.next(), Some("[jit1] loop" | "[jit2] loop"))
    });
    assert!(lists_loop, "{map}");
}

/// spec 015 FR12: a constant runs once and is never compiled, also where every function is compiled at its first run:
/// there is no batch without a function.
#[test]
fn a_constant_is_never_compiled() {
    let Some(r) = run("hot_loop", "jit-threshold=1", &[]) else {
        return;
    };
    r.batch_of("loop");
    let empty = r.log.lines().find(|l| l.ends_with(" 0 functions)"));
    assert_eq!(empty, None, "{}", r.log);
}

/// spec 015 FR12: code compiled quickly counts its runs, and its batch is compiled again with the thorough register
/// allocator after `jit-tier2` more of them. With `jit-tier2=0` it is compiled thoroughly at once, and never again.
#[test]
fn a_quick_batch_is_compiled_again() {
    let of = |tier2: u32| {
        run(
            "hot_loop",
            &format!("jit-threshold=64,jit-tier2={tier2}"),
            &[],
        )
    };
    let (Some(two), Some(one)) = (of(1000), of(0)) else {
        return;
    };
    assert_eq!((&*two.said, &*one.said), ("29998\n", "29998\n"));
    let again = |r: &Run| {
        let mut lines = r.log.lines();
        lines.position(|l| l.starts_with("slean-ir jit: tier 2: loop ("))
    };
    assert!(again(&two) > Some(two.batch_of("loop").0), "{}", two.log);
    one.batch_of("loop");
    assert_eq!(again(&one), None, "{}", one.log);
}

/// spec 015 FR12: 48 tasks run the same functions while their batches are compiled at their first run, published, and
/// compiled again after three more, all calling one another through entry slots. A slot without code ends the process.
#[test]
fn threads_call_a_batch_while_it_is_compiled_again() {
    for _ in 0..12 {
        let Some(r) = run("tier_threads", "jit-threshold=1,jit-tier2=3", &[]) else {
            return;
        };
        assert_eq!(r.said, "294039\n");
    }
}
