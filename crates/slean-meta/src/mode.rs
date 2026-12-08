//! Fast-mode switches (ELABORATOR.md §5): algorithmic changes that keep Lean's outcomes
//! (messages, verdicts, declarations) but not necessarily its heartbeat counts or proof terms.
//! Each change is its own switch, measured and checked by the oracle (`--slean-env`), and
//! graduates to the default once the oracle shows identical outcomes.
//!
//! `SLEAN_META_FAST=<switches|all|none>` (comma-separated; default none) turns them on. Which
//! ports are in use at all is `SLEAN_RUST` (slean-leanobj's `port`).

use std::sync::OnceLock;

/// The fast-mode switches, as parsed from `SLEAN_META_FAST`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Switches {
    All,
    Some(Vec<String>),
}

impl Switches {
    pub fn parse(v: Option<&str>) -> Switches {
        match v.map(str::trim) {
            Some("all") => Switches::All,
            None | Some("") | Some("none") => Switches::Some(Vec::new()),
            Some(v) => Switches::Some(
                v.split(',')
                    .map(str::trim)
                    .filter(|s| !s.is_empty())
                    .map(String::from)
                    .collect(),
            ),
        }
    }

    pub fn contains(&self, switch: &str) -> bool {
        match self {
            Switches::All => true,
            Switches::Some(v) => v.iter().any(|s| s == switch),
        }
    }
}

/// Whether the fast-mode change `switch` is on (read once per process).
pub fn fast(switch: &str) -> bool {
    static SWITCHES: OnceLock<Switches> = OnceLock::new();
    SWITCHES
        .get_or_init(|| Switches::parse(std::env::var("SLEAN_META_FAST").ok().as_deref()))
        .contains(switch)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn default_is_none() {
        assert!(!Switches::parse(None).contains("tc-lazy-levels"));
        assert!(!Switches::parse(Some("none")).contains("tc-lazy-levels"));
    }

    #[test]
    fn lists_and_all() {
        let s = Switches::parse(Some(" tc-lazy-levels , whnf-cache,"));
        assert!(s.contains("tc-lazy-levels"));
        assert!(s.contains("whnf-cache"));
        assert!(!s.contains("other"));
        assert!(Switches::parse(Some("all")).contains("anything"));
    }
}
