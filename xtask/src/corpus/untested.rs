//! spec 040 FR122: what the reference's own build says nothing of, because something wasn't there: a download, a program, a library or a
//! file that the repository doesn't hold. Both builds fail then, in the same way, and until Dec 24 that counted as agreement: Veil had
//! never been built here, cvc5's archive missing, and stood among the packages that agree.

use super::compare::{JOB_MARKS, NormalizedLog, Side, block_head};
use slean_oracle::process::Exit;
use std::collections::BTreeMap;

/// Programs that get something from elsewhere.
const FETCH: [&str; 10] = [
    "curl", "wget", "git", "gh", "npm", "npx", "yarn", "pnpm", "pip", "uv",
];

/// What a compiler, a linker or a download says of something that isn't there.
const ABSENT: [&str; 9] = [
    "Could not resolve host",
    "Failed to connect to",
    "Recv failure",
    "failed to fetch",
    "unable to find library -l",
    "cannot find -l",
    "clang: error: no such file or directory: '",
    ".h' file not found",
    ".h: No such file or directory",
];

/// What a failed job block lacked, None where it failed by itself.
fn lacked(block: &str) -> Option<String> {
    let mut lines = block.lines().skip(1).map(str::trim).peekable();
    while let Some(l) = lines.next() {
        let quoted = |start: &str| l.strip_prefix(start)?.split('\'').next();
        if let Some(program) = quoted("could not execute external process '") {
            return Some(format!("no `{program}` on this machine"));
        }
        let fetches = quoted("error: external command '").and_then(|c| c.rsplit('/').next());
        if let Some(program) = fetches.filter(|p| FETCH.contains(p)) {
            return Some(format!("`{program}` failed"));
        }
        if ABSENT.iter().any(|said| l.contains(said)) {
            return Some(l.strip_prefix("error: ").unwrap_or(l).to_string());
        }
        // (what a file reads while it's built; a library whose own files the repository doesn't hold fails by itself)
        let read = l.contains(".lean:") && l.ends_with("no such file or directory (error code: 2)");
        let file = lines.peek().filter(|_| read);
        if let Some(file) = file.and_then(|next| next.strip_prefix("file: ")) {
            return Some(format!("no file {file}"));
        }
    }
    None
}

/// The targets of which a build of the reference's says nothing, each with what it lacked.
pub fn of(log: &NormalizedLog) -> BTreeMap<String, String> {
    let failed = log.blocks.iter().filter_map(|b| {
        let (mark, _, target) = block_head(b)?;
        Some((target.to_string(), lacked(b).filter(|_| mark == '✖')?))
    });
    failed.collect()
}

/// Whether a build that ended well built nothing (`Nothing to build.`: the package names no default target).
pub fn nothing(side: &Side) -> bool {
    side.exit == Exit::Code(0)
        && side.log.jobs.is_none()
        && !side.log.blocks.iter().any(|b| b.starts_with(JOB_MARKS))
}

/// How a build ends, and its log, without the targets `not`: where they were all that failed, it ended well.
pub fn without(side: &Side, not: &BTreeMap<String, String>) -> (Exit, NormalizedLog) {
    let mut log = side.log.clone();
    log.blocks
        .retain(|b| block_head(b).is_none_or(|(_, _, target)| !not.contains_key(target)));
    log.summary
        .retain(|l| l.strip_prefix("- ").is_none_or(|t| !not.contains_key(t)));
    if log.summary.iter().any(|l| l.starts_with("- ")) || side.exit == Exit::Code(0) {
        return (side.exit, log);
    }
    log.summary.clear();
    (Exit::Code(0), log)
}

/// What a build lacked, a line for each thing, with the targets that needed it.
pub fn lines(not: &BTreeMap<String, String>) -> Vec<String> {
    let mut by: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    for (target, what) in not {
        by.entry(what).or_default().push(target);
    }
    let line = |(what, targets): (&&str, &Vec<&str>)| {
        let more = targets.len().saturating_sub(6);
        let shown = targets[..targets.len() - more].join(", ");
        let more = (more > 0)
            .then(|| format!(" and {more} more"))
            .unwrap_or_default();
        format!("not tested, {what}: {shown}{more}")
    };
    by.iter().map(line).collect()
}

#[cfg(test)]
mod tests {
    use super::super::compare::{Verdict, compare, compare_lean_results, normalize_log};
    use super::*;

    fn verdicts(r: (i32, &str), s: (i32, &str)) -> (Verdict, Vec<String>) {
        let none = BTreeMap::new();
        let logs = [r.1, s.1].map(|t| normalize_log(t, &[]));
        let side = |exit, log| Side {
            exit: Exit::Code(exit),
            log,
            outputs: &none,
            packs: None,
        };
        let (r, s) = (side(r.0, &logs[0]), side(s.0, &logs[1]));
        let lean = compare_lean_results(&r, &s);
        let whole = compare(&r, &s, 5);
        assert_eq!(
            whole.0 == Verdict::NotAllTested,
            lean.0 == Verdict::NotAllTested
        );
        lean
    }

    /// spec 040 FR122: a package whose `curl` fails on both sides is not tested, and doesn't agree; what each target
    /// lacked is said.
    #[test]
    fn a_download_that_fails_on_both_sides_is_no_agreement() {
        let curl = "✔ [1/4] Built A (1s)\n✖ [2/4] Running p/lib\ntrace: .> curl -o x http://127.0.0.1:1/x\ninfo: stderr:\n\
                    curl: (7) Failed to connect to 127.0.0.1 port 1\nerror: external command 'curl' exited with code 7\n\
                    Some required targets logged failures:\n- p/lib\nerror: build failed\n";
        let (v, why) = verdicts((1, curl), (1, curl));
        assert_eq!(v, Verdict::NotAllTested);
        assert!(!v.agrees());
        assert_eq!(why.len(), 1, "{why:?}");
        assert!(
            why[0].starts_with("not tested, ") && why[0].ends_with(": p/lib"),
            "{why:?}"
        );
        // Beside a target that fails by itself it's no less untested, and what differs still does.
        let own = |error: &str| {
            let block = format!("✖ [3/4] Building B (1s)\nerror: B.lean:1:0: {error}\nSome");
            let failed = curl.replacen("Some", &block, 1);
            failed.replace("- p/lib\n", "- B\n- p/lib\n")
        };
        assert_eq!(
            verdicts((1, &own("x")), (1, &own("x"))).0,
            Verdict::NotAllTested
        );
        assert_eq!(
            verdicts((1, &own("x")), (1, &own("y"))).0,
            Verdict::LeanDiffers
        );
        assert_eq!(verdicts((1, &own("x")), (1, curl)).0, Verdict::LeanDiffers);
        // A target that only slean's build lacks something for is a difference.
        let built =
            "✔ [1/2] Built A (1s)\n✔ [2/2] Ran p/lib\nBuild completed successfully (2 jobs).\n";
        assert_eq!(verdicts((0, built), (1, curl)).0, Verdict::LeanDiffers);
    }

    /// spec 040 FR122: what counts as something that isn't there, and what as a target that fails by itself.
    #[test]
    fn what_isn_t_there_is_told_from_what_fails() {
        let block = |said: &str| format!("✖ Building X\ninfo: stderr:\n{said}");
        for (said, want) in [
            (
                "could not execute external process 'cargo'\nerror: external command 'cargo' exited with code 255",
                "no `cargo` on this machine",
            ),
            (
                "ld.lld: error: unable to find library -lleantls",
                "ld.lld: error: unable to find library -lleantls",
            ),
            (
                "/usr/bin/ld: cannot find -lleantls: No such file or directory",
                "/usr/bin/ld: cannot find -lleantls: No such file or directory",
            ),
            (
                "error: failed to fetch GitHub release (run with '-v' for details)",
                "failed to fetch GitHub release (run with '-v' for details)",
            ),
            (
                "error: C.lean:1:0: no such file or directory (error code: 2)\n  file: .data/c.txt",
                "no file .data/c.txt",
            ),
        ] {
            assert_eq!(lacked(&block(said)).as_deref(), Some(want));
        }
        for said in [
            "error: X.lean:1:22: Unknown identifier `foo`",
            "error: no such file or directory (error code: 2)\n  file: /w/Examples.lean",
            "error: no such file or directory (error code: 2)\n  file: /w/kernel/Corpus",
            "/usr/bin/ld: relocation R_X86_64_32 can not be used when making a shared object\nerror: external command 'cc' exited with code 1",
            "error: Lean exited with code 1",
        ] {
            assert_eq!(lacked(&block(said)), None, "{said}");
        }
        // Said by a target that was built all the same, it stands for nothing.
        assert!(
            of(&normalize_log(
                "⚠ [1/1] Built A\ninfo: Failed to connect to x\n",
                &[]
            ))
            .is_empty()
        );
    }

    /// spec 040 FR122: a build with nothing to build is not tested either.
    #[test]
    fn nothing_to_build_is_no_agreement() {
        let empty =
            "Nothing to build.\nwarning: no targets specified and no default targets configured\n";
        for empty in [empty, ""] {
            assert_eq!(verdicts((0, empty), (0, empty)).0, Verdict::NotAllTested);
        }
        let built = "✔ [1/1] Built A (1s)\nBuild completed successfully (1 jobs).\n";
        assert_eq!(verdicts((0, built), (0, built)).0, Verdict::LeanMatch);
        // (all up to date)
        let kept = "Build completed successfully (1 jobs).\n";
        assert_eq!(verdicts((0, kept), (0, kept)).0, Verdict::LeanMatch);
    }
}
