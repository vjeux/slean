//! spec 004 FR93: what a check that goes by random numbers asked, as one line of its output. The full check keeps it with the check's answer.
//!
//! Dec 26, 2026: slean 1.23.0 was public when somebody looked for numbers that had been red on `main` that day, and that nobody had asked of the
//! release's own programs: there were fifteen. Twelve were right then, and in three of those runs the very case that had been red was left out,
//! which only their logs told.

use crate::hash::H;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

/// The cases of one run.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Cases {
    /// A digest of all that was asked: the same random numbers ask something else once the check is another, or a list or Lean's tests that it
    /// takes its cases from. None where the run ended before it had said it.
    pub asked: String,
    /// The cases that were wrong, by names that they have in each run with the same numbers.
    #[serde(default, skip_serializing_if = "BTreeSet::is_empty")]
    pub wrong: BTreeSet<String>,
    /// Those that weren't compared, though the run may be right: why.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub left_out: BTreeMap<String, String>,
}

/// Whether the case `part` is `whole`, or a part of it.
pub fn is_part(whole: &str, part: &str) -> bool {
    let rest = part.strip_prefix(whole);
    rest.is_some_and(|rest| rest.is_empty() || rest.starts_with(' '))
}

/// How the line begins.
const LINE: &str = "cases: ";

impl Cases {
    pub fn new(asked: H) -> Cases {
        Cases {
            asked: asked.hex(),
            ..Cases::default()
        }
    }

    /// The line. (It's printed before a check's last one, which says how it ended.)
    pub fn line(&self) -> String {
        let text = serde_json::to_string(self).expect("a run's cases have a JSON form");
        format!("{LINE}{text}")
    }

    /// What a check said of its cases in `log`.
    pub fn in_log(log: &str) -> Option<Cases> {
        let mut lines = log.lines().rev().filter_map(|l| l.strip_prefix(LINE));
        lines.find_map(|l| serde_json::from_str(l).ok())
    }

    /// Why this run, a right one, says nothing of the case `wrong` of another one with the same numbers: it left it out, or a part of it, or all
    /// that it's a part of. (A name's parts have a space between them: a file, a question in it.)
    pub fn leaves_out(&self, wrong: &str) -> Option<String> {
        let mut out = self.left_out.iter();
        let (name, why) =
            out.find(|(name, _)| is_part(name, wrong) || is_part(wrong, name.as_str()))?;
        Some(format!("{name} is left out: {why}"))
    }

    /// The same where the other one has no name for what was wrong, by all that it `said`: any case that's left out may be the one, but for those of
    /// another file where that names one.
    pub fn leaves_out_of(&self, said: &str) -> Option<String> {
        let file = |name: &str| {
            let first = name.split(' ').next().unwrap_or_default();
            let first = first.rsplit('/').next().unwrap_or_default();
            first.ends_with(".lean").then(|| first.to_string())
        };
        let may_be = |name: &str| match file(name) {
            Some(file) => said.contains(&file) || !said.contains(".lean"),
            None => true,
        };
        let mut out = self.left_out.iter();
        let (name, why) = out.find(|(name, _)| may_be(name))?;
        Some(format!("{name} is left out: {why}"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR93: a check's log says what it asked, whatever stands around that; and a case is left out with the file that it's in, or where a
    /// question of its own is.
    #[test]
    fn a_log_says_what_was_asked() {
        let mut cases = Cases::new(crate::hash::bytes(b"what was asked"));
        cases.wrong.insert("a.lean hover 3:4".into());
        (cases.left_out).insert("b.lean".into(), "it has no end\nin \"time\"".into());
        (cases.left_out).insert("c.lean 7: x = y".into(), "a limit".into());
        let line = cases.line();
        assert_eq!(line.lines().count(), 1);
        let log = format!("some words\ncases: none of these\n{line}\nx: 3 cases, all right\n");
        assert_eq!(Cases::in_log(&log), Some(cases.clone()));
        assert_eq!(Cases::in_log("cases: 3\nx: 3 cases\n"), None);
        for wrong in ["b.lean", "b.lean hover 1:2", "c.lean", "c.lean 7: x = y"] {
            assert!(cases.leaves_out(wrong).is_some(), "{wrong}");
        }
        for right in [
            "a.lean",
            "b.lea",
            "b.leann",
            "c.lean 7",
            "c.lean 70: x = y",
            "",
        ] {
            assert_eq!(cases.leaves_out(right), None, "{right}");
        }
    }
}
