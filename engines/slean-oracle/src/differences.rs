//! Tests whose difference from the reference is a documented one (spec 040 FR88): an item listed in
//! `data/differences.txt`, with the DIFFERENCES.md section that describes its difference, is reported
//! as declined, "difference: <section> (DIFFERENCES.md)", while its output differs, instead of
//! failing, or while it never runs slean, for want of a tool that slean's toolchains leave out. A listed item failing otherwise (a crash, a timeout, another exit) still fails, and so does one
//! that passes, whose entry would hide the next difference. Each entry needs its exemption approved (Dec 19:
//! tests/elab/KyleAlg.lean, whose `Meta.reduce` DAG sizes show the arena's shared equal parts).

use crate::corpus::{ItemResult, Status};
use std::collections::BTreeMap;

/// The tracked list.
pub const LIST: &str = include_str!("../data/differences.txt");

/// The decline reason of a listed item, before its section: `--strict` lets it pass (spec 040 FR20).
pub const REASON: &str = "difference";

/// Whether a failure is the listed difference alone: the run ended as the reference's did, and only what it printed differs,
/// or the files that it wrote do, and exactly as the entry says of them (`what`): whatever else differs in a module is new.
///
/// A test of Lean's that slean refuses on purpose fails, and says each of the things after `refused: `, with ` & ` between them, the
/// failed targets that `lake` names in the order of their names ([`by_name`]). One that passes and has other files on purpose has those
/// after `writes: ` and no more.
fn is_listed(detail: &str, what: &str) -> bool {
    let in_one_line = |text: &str| text.split_whitespace().collect::<Vec<_>>().join(" ");
    if let Some(says) = what.strip_prefix("refused: ") {
        let said = in_one_line(&by_name(detail));
        let failed = said.starts_with("the test fails (exit code 1): ");
        return failed && says.split(" & ").all(|says| said.contains(says));
    }
    if let Some(files) = what.strip_prefix("writes: ") {
        let (first, others) = detail.split_once('\n').unwrap_or((detail, ""));
        let passes = first.starts_with("the test passes, but its build outputs differ");
        let others: Vec<String> = others.lines().map(in_one_line).collect();
        return passes && others.iter().eq(files.split(" & "));
    }
    match detail.strip_prefix("outputs differ: ") {
        Some(files) => files == what,
        None => detail.starts_with("output differs") && what.is_empty(),
    }
}

/// The line before the targets that `lake` names as failed.
const FAILED: &str = "Some required targets logged failures:";

/// `said` with those targets in the order of their names. `lake` names them as they ended, and which of two modules ends first is the
/// machine's to say.
fn by_name(said: &str) -> String {
    let mut lines: Vec<&str> = said.lines().map(str::trim).collect();
    let after = lines.iter().position(|line| *line == FAILED);
    if let Some(at) = after {
        let targets = &mut lines[at + 1..];
        let many = targets.iter().take_while(|t| t.starts_with("- ")).count();
        targets[..many].sort_unstable();
    }
    lines.join("\n")
}

/// Whether Mathlib's module `id`, whose files are the reference's but for `why` ([`crate::olean_store::equivalent_parts`]), is
/// on the list with that very difference.
pub fn is_known_module(list: &BTreeMap<(String, String), String>, id: &str, why: &str) -> bool {
    let entry = list.get(&("mathlib-modules".to_string(), id.to_string()));
    let what = entry.and_then(|entry| entry.split_once(" | "));
    what.is_some_and(|(_, what)| what.ends_with(&crate::modules::not_the_module(why)))
}

/// Applies the list (parsed as [`crate::deferred::parse`] reads such lists) to a corpus's results: a listed
/// item whose output differs is declined, and one that passes fails, since its entry would hide the next
/// difference.
pub fn apply(list: &BTreeMap<(String, String), String>, corpus: &str, results: &mut [ItemResult]) {
    let corpus = crate::deferred::list_corpus(corpus);
    for r in results.iter_mut() {
        let Some(why) = list.get(&(corpus.to_string(), r.id.clone())) else {
            continue;
        };
        let (section, what) = why.split_once(" | ").unwrap_or((why, ""));
        match r.status {
            Status::Fail if is_listed(&r.detail, what) => {
                r.status = Status::Declined;
                r.decline_reason = Some(format!("{REASON}: {section} (DIFFERENCES.md)"));
            }
            // (a test that does nothing where a tool is missing that slean leaves out)
            Status::Declined if r.decline_reason.as_deref() == Some(crate::corpus::NOT_RUN) => {
                r.decline_reason = Some(format!("{REASON}: {section} (DIFFERENCES.md)"));
            }
            Status::Fail => r.detail.push_str(
                "\n(listed in data/differences.txt, but this failure is not an output difference, or not the one there, so it fails)",
            ),
            Status::Pass => {
                r.status = Status::Fail;
                r.detail = "listed in data/differences.txt, and passes: take it out of the list".into();
            }
            _ => {}
        }
    }
}

/// The tests on [`LIST`] that say what's known to differ only where a line of their own asks for it: each test's file, and that line.
const SHOWS: &[(&str, &str)] = &[
    // (the code of the eliminators of a type with a computed field, by that of `f._impl` in the place of `f`)
    (
        "computedFieldsCode.lean",
        "set_option trace.compiler.ir.result true",
    ),
];

/// `text`, Lean's test `file`, for a check that changes the test or asks an editor's server about it. Such a check compares what the test says
/// beside what's known: that comes in another order, at another place, or not at all once the test has a mistake in it. So the line that asks
/// for it ([`SHOWS`]) is a comment there. No place in the text changes.
pub fn without_what_it_shows(file: &str, text: &str) -> String {
    let Some((_, line)) = SHOWS.iter().find(|(f, _)| *f == file) else {
        return text.to_string();
    };
    let shown = |l: &str| match l.trim_end() == *line {
        true => format!("--{}", &l[2..]),
        false => l.to_string(),
    };
    text.split_inclusive('\n').map(shown).collect()
}

/// What a build with AddressSanitizer may say otherwise because it's slow, and no other build: the corpus, the test, all that differs as it's
/// told, and why. Any other text of that test is a failure as before, one with a report of the sanitizer in it for one.
const OF_A_SANITIZER: &[(&str, &str, &str, &str)] = &[
    // Difference-Approved: coordinator, Dec 26 2026. A task that slept 300 ms asks whether one that slept 50 ms is done. The first question to the
    // native engine on a task's thread frees the environment kept of the last one there, which takes this build 330 to 430 ms.
    (
        "lean-tests",
        "tests/elab/task_iterators.lean",
        "output differs from the reference's (- reference, + slean):
+Results: [(sorry, false), (exact, false), (skip, false)]
+FAILED: Task 1 did not see Task 2 complete (suggests sequential execution)
+task_iterators.lean:272:0-272:11: error: ❌️ Docstring on `#guard_msgs` does not match generated message:
+
+- info: Results: [(sorry, true), (exact, false), (skip, false)]
+- PASSED: Task 1 observed Task 2 completed (parallel execution verified)
++ info: Results: [(sorry, false), (exact, false), (skip, false)]
++ FAILED: Task 1 did not see Task 2 complete (suggests sequential execution)",
        "a test by the clock, on a build with AddressSanitizer",
    ),
];

/// Declines what differs in [`OF_A_SANITIZER`]'s way alone, where the slean that ran is such a build (`sanitizer`). It's chance whether such a
/// test is lost: one that passes is right.
pub fn apply_of_a_sanitizer(sanitizer: bool, corpus: &str, results: &mut [ItemResult]) {
    let corpus = crate::deferred::list_corpus(corpus);
    for r in results
        .iter_mut()
        .filter(|r| sanitizer && r.status == Status::Fail)
    {
        let is = |(c, id, detail, _): &&(&str, &str, &str, &str)| {
            (*c, *id, *detail) == (corpus, r.id.as_str(), r.detail.trim_end())
        };
        if let Some((.., why)) = OF_A_SANITIZER.iter().find(is) {
            r.status = Status::Declined;
            r.decline_reason = Some(format!("{REASON}: {why}"));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::corpus::Mode;

    fn result(id: &str, status: Status, detail: &str) -> ItemResult {
        ItemResult {
            status,
            detail: detail.into(),
            reference_ok: Some(true),
            ..ItemResult::new(id, Mode::Elab)
        }
    }

    /// spec 040 FR88: a listed test whose output differs is declined with its DIFFERENCES.md
    /// section; a listed test that crashes still fails, and so does one that passes; an unlisted test
    /// failing the same way fails, and one that passes passes (positive controls); every entry of the
    /// tracked list names its section.
    #[test]
    fn documented_differences_are_declined_with_their_section() {
        let list = crate::deferred::parse(
            "# header\nlean-tests tests/elab/a.lean  # Terms share their equal parts\nlean-tests tests/elab/b.lean  # S\nlean-tests tests/elab/c.lean  # S\nlean-tests tests/pkg/f  # No tool\n",
        );
        assert!(
            crate::deferred::parse(LIST)
                .iter()
                .all(|((c, _), why)| !c.is_empty() && !why.is_empty())
        );
        let diff = "output differs from the reference's (- reference, + slean):\n+37\n-43";
        let mut rs = vec![
            result("tests/elab/a.lean", Status::Fail, diff),
            result(
                "tests/elab/b.lean",
                Status::Fail,
                "exit: reference exit code 0, slean killed by signal 6",
            ),
            result("tests/elab/c.lean", Status::Pass, ""),
            result("tests/elab/d.lean", Status::Fail, diff),
            result("tests/elab/e.lean", Status::Pass, ""),
        ];
        for id in ["tests/pkg/f", "tests/pkg/g"] {
            let mut r = result(id, Status::Declined, "");
            r.decline_reason = Some(crate::corpus::NOT_RUN.into());
            rs.push(r);
        }
        apply(&list, "lean-tests", &mut rs);
        assert_eq!(rs[0].status, Status::Declined);
        assert_eq!(
            rs[0].decline_reason.as_deref(),
            Some("difference: Terms share their equal parts (DIFFERENCES.md)")
        );
        assert_eq!(rs[1].status, Status::Fail);
        assert!(rs[1].detail.contains("not an output difference"));
        assert_eq!(rs[2].status, Status::Fail);
        assert!(rs[2].detail.contains("take it out of the list"));
        assert_eq!((rs[3].status, rs[4].status), (Status::Fail, Status::Pass));
        let why = |r: &ItemResult| r.decline_reason.clone().unwrap();
        assert_eq!(why(&rs[5]), "difference: No tool (DIFFERENCES.md)");
        assert_eq!(why(&rs[6]), crate::corpus::NOT_RUN);
    }

    /// spec 040 FR88: a check that changes a test asks it without the line that shows what's known to differ, and every place in it stays: in that
    /// test alone, whose entry is on the list, and that line alone.
    #[test]
    fn a_test_is_asked_without_what_it_shows_otherwise() {
        let list = crate::deferred::parse(LIST);
        for (file, line) in SHOWS {
            let text = format!("{line}\r\n\n  {line}\ninductive A\n{line} in\n{line}");
            let asked = without_what_it_shows(file, &text);
            assert_ne!(asked, text);
            let places = |t: &str| t.lines().map(|l| l.chars().count()).collect::<Vec<_>>();
            assert_eq!(places(&asked), places(&text));
            let differ = |(a, b): (&str, &str)| a == b || a.starts_with("--");
            assert!(asked.lines().zip(text.lines()).all(differ));
            let kept: Vec<&str> = asked.lines().filter(|l| !l.starts_with("--")).collect();
            assert_eq!(
                kept,
                [
                    "",
                    &format!("  {line}"),
                    "inductive A",
                    &format!("{line} in")
                ]
            );
            assert_eq!(without_what_it_shows("another.lean", &text), text);
            let id = ("lean-tests".to_string(), format!("tests/elab/{file}"));
            assert!(list.contains_key(&id), "{file}");
        }
    }

    /// spec 040 FR88: a listed module of Mathlib's is declined while its files differ as its entry says, and fails when they
    /// differ in another way, or when the entry doesn't say how.
    #[test]
    fn a_module_differs_as_its_entry_says() {
        let list = crate::deferred::parse(
            "mathlib-modules A.B  # Generated IDs | ir, olean (not the reference's module: two more)\nmathlib-modules A.C  # Generated IDs\n",
        );
        let files = "outputs differ: ir, olean (not the reference's module: two more)";
        let mut rs = vec![
            result("A.B", Status::Fail, files),
            result("A.B", Status::Fail, &format!("{files}, ilean")),
            result("A.B", Status::Fail, &files.replace("two", "three")),
            result("A.B", Status::Fail, &format!("messages differ\n{files}")),
            result("A.B", Status::Pass, ""),
            result("A.C", Status::Fail, files),
        ];
        apply(&list, "mathlib-modules", &mut rs);
        assert_eq!(
            rs[0].decline_reason.as_deref(),
            Some("difference: Generated IDs (DIFFERENCES.md)")
        );
        assert!(rs[1..].iter().all(|r| r.status == Status::Fail), "{rs:?}");
        assert!(rs[1].detail.contains("not the one there"));
        for (id, why, known) in [
            ("A.B", "two more", true),
            ("A.B", "more", false),
            ("A.B", "two more; and another", false),
            ("A.C", "two more", false),
            ("A.D", "two more", false),
        ] {
            assert_eq!(is_known_module(&list, id, why), known, "{id}: {why}");
        }
    }

    /// spec 040 FR88: a listed test that slean refuses is declined where it says all that its entry has, and one that has other files where
    /// they are those of its entry; each fails when one more is there or one less, or when it ended otherwise. In which order `lake` names
    /// the failed targets doesn't matter.
    #[test]
    fn a_test_is_refused_or_writes_as_its_entry_says() {
        let list = crate::deferred::parse(concat!(
            "lean-tests tests/pkg/a  # No check | refused: 'x' wasn't checked & Some required targets logged failures: - A.B - A.C error\n",
            "lean-tests tests/pkg/b  # No check | writes: B.olean: other axioms & C.olean: other axioms\n",
        ));
        let refused = "the test fails (exit code 1): 'x' wasn't checked\n  Some required targets logged failures:\n  - A.B\n  - A.C\n  error";
        let writes = "the test passes, but its build outputs differ from the reference's (2 file(s)):\n  B.olean: other axioms\nC.olean: other axioms";
        let cases = [
            ("a", refused.to_string(), true),
            (
                "a",
                refused.replace("  - A.B\n  - A.C\n", "  - A.C\n  - A.B\n"),
                true,
            ),
            (
                "a",
                refused.replace("  - A.B\n  - A.C\n", "  - A.D\n  - A.C\n  - A.B\n"),
                false,
            ),
            ("a", refused.replace("  - A.B\n", ""), false),
            ("a", refused.replace("'x'", "'y'"), false),
            (
                "a",
                refused.replace("  - A.C\n", "  - A.C\n  - A.D\n"),
                false,
            ),
            (
                "a",
                refused.replace("exit code 1", "killed by signal 6"),
                false,
            ),
            (
                "a",
                refused.replace("the test fails", "output differs"),
                false,
            ),
            ("b", writes.to_string(), true),
            ("b", format!("{writes}\nD.olean: other axioms"), false),
            ("b", writes.replace("\nC.olean: other axioms", ""), false),
            (
                "b",
                writes.replace("C.olean: other axioms", "C.olean: other"),
                false,
            ),
            (
                "b",
                writes.replace("the test passes", "the test fails"),
                false,
            ),
        ];
        for (id, detail, listed) in cases {
            let mut rs = [result(&format!("tests/pkg/{id}"), Status::Fail, &detail)];
            apply(&list, "lean-tests", &mut rs);
            let reason = listed.then_some("difference: No check (DIFFERENCES.md)");
            assert_eq!(rs[0].decline_reason.as_deref(), reason, "{detail}");
        }
    }

    /// spec 040 FR88: what a build with the sanitizer may say otherwise is that whole text of that test on such a build. It fails on any other
    /// build, with a line more or less, as another test, and where the run ended otherwise; and where the test passes it's right.
    #[test]
    fn what_a_sanitizer_makes_late_excuses_itself_alone() {
        for (corpus, id, detail, _) in OF_A_SANITIZER {
            let of = |sanitizer: bool, corpus: &str, id: &str, status: Status, detail: &str| {
                let mut rs = [result(id, status, detail)];
                apply_of_a_sanitizer(sanitizer, corpus, &mut rs);
                rs[0].status
            };
            assert_eq!(of(true, corpus, id, Status::Fail, detail), Status::Declined);
            assert_eq!(of(true, corpus, id, Status::Pass, ""), Status::Pass);
            assert_eq!(of(false, corpus, id, Status::Fail, detail), Status::Fail);
            let less = detail.rsplit_once('\n').unwrap().0;
            let report = format!("{detail}\n+==1==ERROR: AddressSanitizer: heap-use-after-free");
            let ended = format!("exit: reference exit code 0, slean exit code 1\n{detail}");
            for other in [less, &report, &ended, "output differs"] {
                assert_eq!(of(true, corpus, id, Status::Fail, other), Status::Fail);
            }
            let another = "tests/elab/task_iterators2.lean";
            assert_eq!(
                of(true, corpus, another, Status::Fail, detail),
                Status::Fail
            );
            assert_eq!(
                of(true, "slean-tests", id, Status::Fail, detail),
                Status::Fail
            );
        }
    }

    /// spec 040 FR88: the section that an entry names is in DIFFERENCES.md, as a heading or as the title of a point.
    #[test]
    fn every_listed_difference_has_its_section() {
        let root = slean_test_env::root();
        let text = std::fs::read_to_string(root.join("DIFFERENCES.md")).unwrap();
        for ((_, id), why) in crate::deferred::parse(LIST) {
            let section = why.split(" | ").next().unwrap();
            let is = |l: &str| l.trim_start_matches('#').trim() == section && l.starts_with('#');
            let point = format!("**{section}.**");
            assert!(
                text.lines().any(is) || text.contains(&point),
                "{id}: {section}"
            );
        }
    }
}
