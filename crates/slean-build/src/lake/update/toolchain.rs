//! `ToolchainVer` (spec 031 FR34): Lake's toolchain versions, ported from Lake/Util/Version.lean and
//! Lake/Util/Date.lean (Copyright Mac Malone; Apache 2.0), for `Workspace.updateToolchain`.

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

/// `ToolchainVer`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ToolchainVer {
    Release(StdVer),
    Nightly((u64, u64, u64), Option<u64>),
    Pr(u64),
    Other(String),
}

const DEFAULT_ORIGIN: &str = "leanprover/lean4";
const PR_ORIGIN: &str = "leanprover/lean4-pr-releases";

/// `Date.ofString?`: `YYYY-MM-DD`, a valid day of a valid month.
fn date(s: &str) -> Option<(u64, u64, u64)> {
    let b = s.as_bytes();
    if b.len() != 10 || b[4] != b'-' || b[7] != b'-' {
        return None;
    }
    let num = |r: std::ops::Range<usize>| s.get(r)?.parse::<u64>().ok();
    let (y, m, d) = (num(0..4)?, num(5..7)?, num(8..10)?);
    let leap = (y % 4 == 0 && y % 100 != 0) || y % 400 == 0;
    let days = match m {
        1 | 3 | 5 | 7 | 8 | 10 | 12 => 31,
        4 | 6 | 9 | 11 => 30,
        2 if leap => 29,
        2 => 28,
        _ => return None,
    };
    (1..=days).contains(&d).then_some((y, m, d))
}

impl ToolchainVer {
    /// `ToolchainVer.ofString`.
    pub fn of_string(ver: &str) -> ToolchainVer {
        let (origin, tag) = match ver.find(':') {
            Some(i) => (&ver[..i], &ver[i + 1..]),
            None => ("", ver),
        };
        let no_origin = origin.is_empty();
        if let Some(v) = tag.strip_prefix('v') {
            if let Some(v) = StdVer::parse(v)
                && (no_origin || origin == DEFAULT_ORIGIN)
            {
                return ToolchainVer::Release(v);
            }
        } else if let Some(rest) = tag.strip_prefix("nightly-") {
            let head: String = rest.chars().take(10).collect();
            if let Some(d) = date(&head) {
                let tail: String = rest.chars().skip(10).collect();
                let rev = tail
                    .strip_prefix("-rev")
                    .and_then(|r| r.parse::<u64>().ok());
                if rest.chars().count() <= 10 || rev.is_some() {
                    if no_origin {
                        return ToolchainVer::Nightly(d, rev);
                    } else if let Some(suffix) = origin.strip_prefix(DEFAULT_ORIGIN)
                        && (suffix.is_empty() || suffix == "-nightly")
                    {
                        return ToolchainVer::Nightly(d, rev);
                    }
                }
            }
        } else if let Some(n) = tag.strip_prefix("pr-release-") {
            if let Ok(n) = n.parse::<u64>()
                && (no_origin || origin == PR_ORIGIN)
            {
                return ToolchainVer::Pr(n);
            }
        } else if let Some(v) = StdVer::parse(ver)
            && (no_origin || origin == DEFAULT_ORIGIN)
        {
            return ToolchainVer::Release(v);
        }
        ToolchainVer::Other(ver.to_string())
    }

    /// `ToolchainVer.ofDir?`: the directory's `lean-toolchain`, trimmed; `None` when missing.
    pub fn of_dir(dir: &std::path::Path) -> Result<Option<ToolchainVer>, String> {
        match std::fs::read_to_string(dir.join("lean-toolchain")) {
            Ok(t) => Ok(Some(ToolchainVer::of_string(
                t.trim_matches(|c: char| c.is_ascii_whitespace()),
            ))),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
            Err(e) => Err(e.to_string()),
        }
    }

    /// `ToolchainVer.blt`.
    pub fn lt(&self, o: &ToolchainVer) -> bool {
        match (self, o) {
            (ToolchainVer::Release(a), ToolchainVer::Release(b)) => a.cmp(b).is_lt(),
            (ToolchainVer::Nightly(d1, r1), ToolchainVer::Nightly(d2, r2)) => {
                d1 < d2 || (d1 == d2 && r1.unwrap_or(0) < r2.unwrap_or(0))
            }
            _ => false,
        }
    }

    /// `ToolchainVer.ble`.
    pub fn le(&self, o: &ToolchainVer) -> bool {
        match (self, o) {
            (ToolchainVer::Release(a), ToolchainVer::Release(b)) => a.cmp(b).is_le(),
            (ToolchainVer::Nightly(d1, r1), ToolchainVer::Nightly(d2, r2)) => {
                d1 < d2 || (d1 == d2 && r1.unwrap_or(0) <= r2.unwrap_or(0))
            }
            (ToolchainVer::Pr(a), ToolchainVer::Pr(b)) => a == b,
            (ToolchainVer::Other(a), ToolchainVer::Other(b)) => a == b,
            _ => false,
        }
    }
}

impl std::fmt::Display for ToolchainVer {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            ToolchainVer::Release(v) => write!(f, "{DEFAULT_ORIGIN}:v{v}"),
            ToolchainVer::Nightly((y, m, d), rev) => {
                write!(f, "{DEFAULT_ORIGIN}:nightly-{y:04}-{m:02}-{d:02}")?;
                if let Some(r) = rev {
                    write!(f, "-rev{r}")?;
                }
                Ok(())
            }
            ToolchainVer::Pr(n) => write!(f, "{PR_ORIGIN}:pr-release-{n}"),
            ToolchainVer::Other(v) => write!(f, "{v}"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 031 FR34: `ToolchainVer.ofString` and its order, as `updateToolchain` compares
    /// toolchains: releases by version (a release candidate before its release), nightlies by
    /// date then revision, other kinds equal only to themselves.
    #[test]
    fn toolchains_read_and_compare_as_lakes() {
        let tc = ToolchainVer::of_string;
        let r = |s: &str| ToolchainVer::Release(StdVer::parse(s).unwrap());
        assert_eq!(tc("leanprover/lean4:v4.36.0"), r("4.36.0"));
        assert_eq!(tc("v4.36.0-rc1"), r("4.36.0-rc1"));
        assert_eq!(tc("4.36.0"), r("4.36.0"));
        assert_eq!(
            tc("leanprover/lean4:nightly-2026-12-01"),
            ToolchainVer::Nightly((2026, 12, 1), None)
        );
        assert_eq!(
            tc("nightly-2026-12-01-rev2"),
            ToolchainVer::Nightly((2026, 12, 1), Some(2))
        );
        assert_eq!(
            tc("nightly-2026-02-30"),
            ToolchainVer::Other("nightly-2026-02-30".into())
        );
        assert_eq!(
            tc("leanprover/lean4-pr-releases:pr-release-123"),
            ToolchainVer::Pr(123)
        );
        assert_eq!(
            tc("other/lean4:v4.36.0"),
            ToolchainVer::Other("other/lean4:v4.36.0".into())
        );
        assert!(r("4.36.0-rc1").lt(&r("4.36.0")) && r("4.35.0").lt(&r("4.36.0-rc1")));
        assert!(r("4.36.0").le(&r("4.36.0")) && !r("4.36.0").lt(&r("4.36.0")));
        let (n1, n2) = (tc("nightly-2026-12-01"), tc("nightly-2026-12-01-rev1"));
        assert!(n1.lt(&n2) && !r("4.36.0").le(&n1) && !n1.le(&r("4.36.0")));
        assert_eq!(
            tc("v4.36.0-rc1").to_string(),
            "leanprover/lean4:v4.36.0-rc1"
        );
        assert_eq!(n2.to_string(), "leanprover/lean4:nightly-2026-12-01-rev1");
    }
}
