//! Tests whose difference from the reference is a documented one (spec 040 FR88): an item listed in
//! `data/differences.txt`, with the DIFFERENCES.md section that describes its difference, is reported
//! as declined, "difference: <section> (DIFFERENCES.md)", while its output differs, instead of
//! failing. A listed item failing otherwise (a crash, a timeout, another exit) still fails; one that
//! passes is reported for removal from the list. Each entry needs its exemption approved (Dec 19:
//! tests/elab/KyleAlg.lean, whose `Meta.reduce` DAG sizes show the arena's shared equal parts).

use crate::corpus::{ItemResult, Status};
use std::collections::BTreeMap;

/// The tracked list.
pub const LIST: &str = include_str!("../data/differences.txt");

/// The decline reason of a listed item, before its section: `--strict` lets it pass (spec 040 FR20).
pub const REASON: &str = "difference";

/// Whether a failure is an output difference alone: the run ended as the reference's did and only
/// what it printed differs.
fn output_only(detail: &str) -> bool {
    detail.starts_with("output differs")
}

/// Applies the list (parsed as [`crate::deferred::parse`] reads such lists) to a corpus's results;
/// notes name listed items that pass.
pub fn apply(
    list: &BTreeMap<(String, String), String>,
    corpus: &str,
    results: &mut [ItemResult],
    notes: &mut Vec<String>,
) {
    let corpus = crate::deferred::list_corpus(corpus);
    for r in results.iter_mut() {
        let Some(section) = list.get(&(corpus.to_string(), r.id.clone())) else {
            continue;
        };
        match r.status {
            Status::Fail if output_only(&r.detail) => {
                r.status = Status::Declined;
                r.decline_reason = Some(format!("{REASON}: {section} (DIFFERENCES.md)"));
            }
            Status::Fail => r.detail.push_str(
                "\n(listed in data/differences.txt, but this failure is not an output difference, so it fails)",
            ),
            Status::Pass => notes.push(format!(
                "{} is listed in data/differences.txt but passes: remove it from the list",
                r.id
            )),
            _ => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::corpus::Mode;

    fn result(id: &str, status: Status, detail: &str) -> ItemResult {
        ItemResult {
            id: id.into(),
            mode: Mode::Elab,
            status,
            detail: detail.into(),
            decline_reason: None,
            reference_ok: Some(true),
            reference_detail: String::new(),
            reference_verdict: None,
            reference_usage: None,
            slean_usage: None,
            explained: None,
        }
    }

    /// spec 040 FR88: a listed test whose output differs is declined with its DIFFERENCES.md
    /// section; a listed test that crashes still fails; a listed test that passes is reported for
    /// removal; an unlisted test failing the same way fails (positive control); every entry of the
    /// tracked list names its section.
    #[test]
    fn documented_differences_are_declined_with_their_section() {
        let list = crate::deferred::parse(
            "# header\nlean-tests tests/elab/a.lean  # Terms share their equal parts\nlean-tests tests/elab/b.lean  # S\nlean-tests tests/elab/c.lean  # S\n",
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
        ];
        let mut notes = vec![];
        apply(&list, "lean-tests", &mut rs, &mut notes);
        assert_eq!(rs[0].status, Status::Declined);
        assert_eq!(
            rs[0].decline_reason.as_deref(),
            Some("difference: Terms share their equal parts (DIFFERENCES.md)")
        );
        assert_eq!(rs[1].status, Status::Fail);
        assert!(rs[1].detail.contains("not an output difference"));
        assert_eq!(notes.len(), 1);
        assert!(notes[0].contains("tests/elab/c.lean"));
        assert_eq!(rs[3].status, Status::Fail);
    }
}
