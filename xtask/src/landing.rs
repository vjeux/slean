//! spec 004 FR79: what a landing waits for: the checks that the files it changes can have broken, and no others. The rest of the full
//! check runs on `main` all the time, and what that finds wrong comes out of `main` at once. (vjeux, Dec 23, 2026: "We need to be
//! correct but the speed right now is unacceptably slow". Until then each landing waited for all 80 checks, 2 1/2 hours of
//! them.)

use std::collections::BTreeSet;

use crate::checks::{Lane, Runs, TABLE, counts, dispatched};

/// Before which landings a check of the full check's has to be right.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Before {
    /// Each.
    Every,
    /// One that changes a file of any of these.
    Of(&'static [Part]),
    /// None: it runs on `main`. (And before a landing that changes the check itself.)
    OnMain,
}

/// What a file belongs to.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Part {
    Elaborator,
    Kernel,
    Compiler,
    /// Modules' files: packs, `.olean`s, the import.
    Packs,
    Lake,
    Editor,
    Runtime,
    /// What writes a module for another kernel to check.
    Exporter,
}
use Part::{Compiler, Editor, Elaborator, Exporter, Kernel, Lake, Packs, Runtime};

const EVERYTHING: &[Part] = &[
    Elaborator, Kernel, Compiler, Packs, Lake, Editor, Runtime, Exporter,
];

/// What the files whose names begin so belong to: the first that fits. A file that none of these names belongs to everything:
/// what every program stands on (`slean-base`, `lean-obj`, `lean-types`, `Cargo.toml`), and what nobody thought of.
const FILES: &[(&str, &[Part])] = &[
    ("engines/slean-kernel/", &[Kernel]),
    ("ports/slean-kernel-lean/", &[Kernel, Elaborator]),
    ("ports/slean-leanexport/", &[Kernel, Exporter]),
    ("engines/slean-term/", &[Kernel, Elaborator]),
    ("ports/slean-meta-arena/", &[Elaborator]),
    ("engines/slean-sat/", &[Elaborator]),
    ("engines/slean-cadical/", &[Elaborator]),
    ("ports/slean-sat-lean/", &[Elaborator]),
    (
        "ports/slean-lean/src/env/",
        &[Elaborator, Packs, Lake, Editor],
    ),
    ("ports/slean-lean/", &[Elaborator, Editor]),
    ("ports/slean-frontend/", &[Elaborator, Kernel, Editor]),
    ("ports/slean-leanobj/", &[Elaborator, Kernel]),
    ("engines/slean-ir/", &[Compiler]),
    ("ports/slean-ir-capi/", &[Compiler]),
    ("proofs/", &[Compiler]),
    ("engines/slean-rt-core/", &[Runtime, Compiler]),
    ("engines/slean-rt/", &[Runtime, Compiler]),
    ("engines/slean-rt-static/", &[Runtime, Compiler]),
    ("engines/slean-base/rebuilds.txt", &[Packs, Lake]),
    ("engines/slean-olean/", &[Packs, Kernel]),
    ("engines/slean-olean-abi/", &[Packs]),
    ("engines/slean-pack/", &[Packs, Lake]),
    ("ports/slean-lake/", &[Lake]),
    ("engines/slean-install/", &[Lake]),
    ("engines/slean-record/", &[Elaborator, Editor]),
    ("engines/slean-snapshot/", &[Editor]),
    ("engines/slean-oracle/", &[Elaborator, Kernel, Compiler]),
    ("tests/kernel-fuzz/", &[Kernel]),
    ("tests/precompile/", &[Compiler]),
    ("tests/lean/adversarial/modules_lake/", &[Lake, Packs]),
    ("tests/lake-inputs/", &[Lake]),
    ("tests/session-tables/", &[Lake]),
    ("tests/lsp-edits/", &[Editor]),
    ("tests/incr-edits/", &[Editor]),
    ("tests/incr-lake/", &[Editor]),
    ("tests/incr-reads/", &[Editor]),
    ("tests/snapshot/", &[Editor]),
    // What the checks before every landing read, and what no check reads but on `main`.
    ("tests/", &[]),
    ("xtask/", &[]),
    ("specs/", &[]),
    ("engines/slean-fuzz/", &[]),
    ("engines/slean-start/", &[]),
    ("engines/slean-test-env/", &[]),
    ("fuzz/", &[]),
    ("perf/", &[]),
    ("corpus/", &[]),
    (".github/", &[]),
    ("NOTICE", &[]),
];

/// Whether `lock`, a change of `Cargo.lock` as `git diff` prints it, takes another release of any crate, which can break
/// anything. One that says only which of our own crates uses which has nothing that their `Cargo.toml`s haven't.
pub(crate) fn takes_another_release(lock: &str) -> bool {
    let line = |l: &str| l.strip_prefix(['+', '-']).map(str::to_string);
    let says = |l: String| {
        ["version = ", "source = ", "checksum = "]
            .iter()
            .any(|what| l.starts_with(what))
    };
    lock.lines().filter_map(line).any(says)
}

fn parts(file: &str) -> &'static [Part] {
    let of = FILES.iter().find(|(start, _)| file.starts_with(start));
    of.map_or(EVERYTHING, |(_, parts)| parts)
}

/// The crate that has `file`: a crate has its directory's name.
fn crate_of(file: &str) -> Option<&str> {
    match file.split('/').collect::<Vec<_>>()[..] {
        ["xtask", _, ..] => Some("xtask"),
        ["engines" | "ports" | "crates", name, _, ..] => Some(name),
        _ => None,
    }
}

/// Whether the check `row` is one of xtask's that `files` change: its task is in a module of theirs.
fn is_changed(row: &str, files: &[&str]) -> bool {
    let mut words = row.split(' ');
    let module = match (words.next(), words.next()) {
        (Some("oracle"), Some(corpus)) => corpus.replace('-', "_"),
        (Some(task), _) => match dispatched().get(task).and_then(|f| f.split_once("::")) {
            Some((module, _)) => module.to_string(),
            None => return false,
        },
        _ => return false,
    };
    let of = |f: &&str| {
        let rest = f.strip_prefix("xtask/src/");
        let rest = rest.and_then(|f| f.strip_prefix(module.as_str()));
        rest.is_some_and(|f| f == ".rs" || f.starts_with('/'))
    };
    files.iter().any(|f| of(f))
}

/// A check as a landing waits for it.
#[derive(Debug, PartialEq)]
pub(crate) struct Waits {
    pub lane: Lane,
    pub minutes: u64,
    /// Its line in [`TABLE`], without what only a machine that counts instructions can say.
    pub row: String,
}

/// What a landing that changes `files` waits for. Documentation alone waits for nothing here.
pub(crate) fn waits_for(files: &[&str]) -> Vec<Waits> {
    let code = |f: &&str| !crate::commits::is_doc_path(f);
    let files: Vec<&str> = files.iter().copied().filter(code).collect();
    if files.is_empty() {
        return Vec::new();
    }
    let of: BTreeSet<Part> = files.iter().flat_map(|f| parts(f)).copied().collect();
    let one = |(row, runs): &(&'static str, Runs)| {
        let Runs::Full(lane, minutes, before) = runs else {
            return None;
        };
        let stands = match before {
            Before::Every => true,
            Before::Of(parts) => parts.iter().any(|p| of.contains(p)),
            Before::OnMain => false,
        };
        let row = without_counting(row);
        if counts(&row) || !(stands || is_changed(&row, &files)) {
            return None;
        }
        // (All crates' tests where one changes: what stands on it can break as well, and one crate's take as long to build.)
        if row == CRATES && !files.iter().any(|f| crate_of(f).is_some()) {
            return None;
        }
        let (lane, minutes) = (*lane, *minutes);
        Some(Waits { lane, minutes, row })
    };
    TABLE.iter().filter_map(one).collect()
}

const CRATES: &str = "crate-tests";

/// `row` without its question of how many instructions its items took.
pub(crate) fn without_counting(row: &str) -> String {
    row.replace(" --costs", "")
}

/// Whether `right`, the lines of the checks that were right on a commit, have what a landing waits for by `row`.
pub(crate) fn is_in(row: &str, right: &BTreeSet<String>) -> bool {
    right.iter().any(|r| without_counting(r) == row)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rows(files: &[&str]) -> Vec<String> {
        waits_for(files).into_iter().map(|w| w.row).collect()
    }

    /// spec 004 FR79: every landing waits for the soundness corpus, slean's tests and the sources' checks, one that changes a crate
    /// for every crate's tests, and for what stands before one of its parts; a file that nobody has placed waits for all
    /// the parts'; documentation for none.
    #[test]
    fn a_landing_waits_for_what_its_files_can_break() {
        let always = [
            "oracle soundness-corpus --exclude tests/lean/adversarial",
            "oracle slean-tests --strict --no-latest --slean {lean} --exclude .scenario",
            "spec-check",
            "lints",
            "other-systems",
        ];
        let lake = rows(&["ports/slean-lake/src/a.rs", "notes.md"]);
        for row in always.iter().chain(&["lake-slean-check", "crate-tests"]) {
            assert!(lake.iter().any(|r| r == row), "{row}: {lake:?}");
        }
        assert!(!lake.iter().any(|r| r.contains("kernel-fuzz")), "{lake:?}");
        let both = rows(&["engines/slean-kernel/src/a.rs", "engines/slean-ir/src/b.rs"]);
        for row in ["crate-tests", "oracle ir-ownership", "oracle registers"] {
            assert!(both.iter().any(|r| r == row), "{row}: {both:?}");
        }
        assert!(both.iter().any(|r| r.contains("kernel-fuzz")), "{both:?}");
        let test = rows(&["tests/lean/a.lean"]);
        for row in always {
            assert!(test.iter().any(|r| r == row), "{row}: {test:?}");
        }
        assert!(
            !test.iter().any(|r| r.starts_with("crate-tests")),
            "{test:?}"
        );
        let all = rows(&["engines/slean-base/src/a.rs"]);
        let new = rows(&["engines/a-new-crate/src/a.rs"]);
        assert_eq!(all.len(), new.len());
        for (row, runs) in TABLE {
            if matches!(runs, Runs::Full(_, _, Before::Every | Before::Of(_))) {
                let row = without_counting(row);
                assert!(
                    all.iter().any(|r| r.starts_with(&row)),
                    "{row} stands before no landing"
                );
            }
        }
        assert_eq!(rows(&["notes.md", "specs/001-a/spec.md"]), [""; 0]);
        assert_eq!(rows(&["README.md", "assets/a.svg"]), [""; 0]);
        // What's placed at no part waits for what every landing does.
        let none = rows(&["NOTICE"]);
        assert_eq!(none, rows(&["NOTICE", "assets/a.svg"]));
        assert!(none.len() < lake.len() && lake.len() < all.len());
        let objects = rows(&["ports/slean-leanobj/src/form.rs"]);
        assert!(objects.iter().any(|r| r.contains("kernel-fuzz")));
        assert!(!objects.iter().any(|r| r == "lake-slean-check"));
    }

    /// spec 004 FR79: another release of a crate waits for everything, a line about who uses one for nothing.
    #[test]
    fn a_lock_file_that_takes_another_release_counts() {
        let head = "--- a/Cargo.lock\n+++ b/Cargo.lock\n@@ -1 +2 @@ name = \"slean-ir\"\n";
        let uses = format!("{head}+ \"slean-os\",\n- \"nix\",\n");
        assert!(!takes_another_release(&uses));
        let other = format!("{head}-version = \"0.9.1\"\n+version = \"0.9.2\"\n");
        assert!(takes_another_release(&other));
    }

    /// spec 004 FR79: a landing that changes a check waits for that check, though it runs on `main` alone else; none waits
    /// for one that only some machines can run.
    #[test]
    fn a_changed_check_has_to_be_right() {
        let of = |file: &str, row: &str| rows(&[file]).iter().any(|r| r.starts_with(row));
        assert!(!of("xtask/src/util.rs", "lake-ram-check"));
        assert!(of("xtask/src/lake_ram_check.rs", "lake-ram-check"));
        assert!(of("xtask/src/lake_slean_check/a.rs", "lake-slean-check"));
        assert!(!of("xtask/src/lake_slean_check.rs", "lake-repeats"));
        assert!(of("xtask/src/kernel_fuzz.rs", "oracle kernel-fuzz"));
        assert!(!of("xtask/src/startup.rs", "startup"));
        for w in waits_for(&["Cargo.toml", "xtask/src/perf.rs"]) {
            assert!(!counts(&w.row), "{}", w.row);
        }
    }

    /// spec 004 FR79: each place in [`FILES`] is there, and a crate has its directory's name.
    #[test]
    fn a_files_part_goes_by_places_that_are_there() {
        let root = crate::util::repo_root();
        for (start, _) in FILES {
            assert!(root.join(start).exists(), "{start}");
        }
        for of in ["engines", "ports", "crates"] {
            for dir in std::fs::read_dir(root.join(of)).unwrap() {
                let dir = dir.unwrap().path();
                let Ok(text) = std::fs::read_to_string(dir.join("Cargo.toml")) else {
                    continue;
                };
                let name = dir.file_name().unwrap().to_string_lossy().into_owned();
                assert!(text.contains(&format!("\nname = \"{name}\"\n")), "{name}");
            }
        }
    }

    /// spec 004 FR79: what ran on several machines counts together, and what the whole full check found counts too.
    #[test]
    fn what_was_right_is_found_by_its_line() {
        let right = |lines: &[&str]| lines.iter().map(|l| l.to_string()).collect();
        let has = |row: &str, lines: &[&str]| is_in(row, &right(lines));
        assert!(has("oracle a --slean x", &["oracle a --costs --slean x"]));
        assert!(!has("oracle a --slean x", &["oracle a --slean x --b"]));
        assert!(!has("crate-tests", &["crate-tests a", "lints"]));
        assert!(has("crate-tests", &["crate-tests"]));
    }
}
