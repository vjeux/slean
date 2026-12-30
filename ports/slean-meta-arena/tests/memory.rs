//! What `Meta`'s arenas hold (spec 027 FR54), through the toolchain's `lean` (spec 004 FR71).
#![cfg(target_os = "linux")] // the peak is read from `/proc`

use std::path::Path;
use std::process::Stdio;
use std::time::{Duration, Instant};

/// Past it a `lean` is taken to never end: each of the files here takes a few seconds.
const LIMIT: Duration = Duration::from_secs(90);

/// The most memory `lean` on four threads held while it compiled `file`, in MiB.
fn peak_mib(lean: &Path, file: &Path) -> u64 {
    let start = Instant::now();
    let mut child = slean_test_env::tools::users_command(lean)
        .args(["-j", "4"])
        .arg(file)
        .env("SLEAN_PROOF_CACHE", "0")
        .env("SLEAN_INTERNAL_NO_SESSION_SERVER", "1")
        .stdout(Stdio::null())
        .spawn()
        .expect("run lean");
    let status = format!("/proc/{}/status", child.id());
    let mut peak_kib = 0;
    loop {
        let text = std::fs::read_to_string(&status).unwrap_or_default();
        let peak = (text.lines().find_map(|l| l.strip_prefix("VmHWM:")))
            .and_then(|l| l.split_whitespace().next()?.parse().ok());
        peak_kib = peak.unwrap_or(peak_kib);
        if let Some(status) = child.try_wait().expect("wait for lean") {
            assert!(status.success(), "{}: {status}", file.display());
            return peak_kib >> 10;
        }
        if start.elapsed() > LIMIT {
            let _ = child.kill();
            panic!("{}: not done after {LIMIT:?}", file.display());
        }
        std::thread::sleep(Duration::from_millis(2));
    }
}

/// spec 027 FR54: 24 theorems, each proved by an evaluation, take on four threads little more than three such evaluations beside what
/// the first of them takes alone: 270 MiB. The threads kept what they had evaluated (GitHub issue #37). (Not beside an empty file: what an
/// import leaves for later counts for whoever reads it first.)
#[test]
fn a_file_of_evaluations_takes_the_memory_of_one_for_each_thread() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let lean = toolchain.join("bin/lean");
    let data = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/data/memory");
    let evaluations = data.join("evaluations.lean");
    let text = std::fs::read_to_string(&evaluations).unwrap();
    let (before, theorems) = text.split_once("\ntheorem ").unwrap();
    let first = theorems.lines().next().unwrap();
    let one =
        std::env::temp_dir().join(format!("slean-one-evaluation-{}.lean", std::process::id()));
    std::fs::write(&one, format!("{before}\ntheorem {first}\n")).unwrap();
    let alone = peak_mib(&lean, &one);
    std::fs::remove_file(&one).unwrap();
    let more = peak_mib(&lean, &evaluations).saturating_sub(alone);
    assert!(
        more < 400,
        "{more} MiB more than the {alone} of one evaluation"
    );
}

/// spec 027 FR54: the questions of one declaration share an arena, however large: with a new one after each
/// large question, a `rfl` that takes 1.4 s took 283, each question working out again what the ones before it
/// had found.
#[test]
fn a_declaration_s_questions_share_a_large_arena() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let data = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/data/memory");
    peak_mib(
        &toolchain.join("bin/lean"),
        &data.join("one_large_declaration.lean"),
    );
}

/// spec 027 FR26: `grind` on one large goal, which it splits into cases, takes 150 MiB beside what an empty file takes. Each case copied
/// all that is known of the goal: 1,100 MiB, where stock Lean takes 140 (GitHub issue #50, whose file this is).
#[test]
fn the_cases_of_a_large_goal_share_what_is_known_of_it() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let lean = toolchain.join("bin/lean");
    let data = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/data/memory");
    let empty = peak_mib(&lean, Path::new("/dev/null"));
    let goal = peak_mib(&lean, &data.join("one_large_goal.lean"));
    let more = goal.saturating_sub(empty);
    assert!(
        more < 400,
        "{more} MiB more than the {empty} of an empty file"
    );
}
