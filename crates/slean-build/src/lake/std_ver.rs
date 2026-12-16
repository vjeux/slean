//! `StdVer` (spec 031 FR53): Lake's standard versions, ported from Lake/Util/Version.lean
//! (Copyright Mac Malone; Apache 2.0), for `ver_range`'s requirement versions.

/// `StdVer`: a major.minor.patch core and an optional `-` suffix.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StdVer {
    pub core: (u64, u64, u64),
    pub special: String,
}

impl StdVer {
    /// `StdVer.parse`, for the versions toolchain names carry (numerals, an optional suffix).
    pub fn parse(s: &str) -> Option<StdVer> {
        crate::lake::toml::decode::parse_std_ver(s).ok()?;
        let (core, special) = match s.find('-') {
            Some(i) => (&s[..i], s[i + 1..].to_string()),
            None => (s, String::new()),
        };
        let nums: Vec<u64> = core
            .split('.')
            .map(|c| c.replace('_', "").parse::<u64>().ok())
            .collect::<Option<_>>()?;
        match nums.as_slice() {
            [a, b, c] => Some(StdVer {
                core: (*a, *b, *c),
                special,
            }),
            _ => None,
        }
    }

    /// `StdVer.compare`: by the core, then a suffixed version before its release.
    pub fn cmp(&self, o: &StdVer) -> std::cmp::Ordering {
        use std::cmp::Ordering::*;
        match self.core.cmp(&o.core) {
            Equal => match (self.special.is_empty(), o.special.is_empty()) {
                (true, true) => Equal,
                (false, true) => Less,
                (true, false) => Greater,
                (false, false) => self.special.cmp(&o.special),
            },
            ord => ord,
        }
    }
}

impl std::fmt::Display for StdVer {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let (a, b, c) = self.core;
        if self.special.is_empty() {
            write!(f, "{a}.{b}.{c}")
        } else {
            write!(f, "{a}.{b}.{c}-{}", self.special)
        }
    }
}
