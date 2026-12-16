//! `Lake.VerRange`, `Lake.VerComparator` and `Lake.InputVer.parse` (src/lake/Lake/Util/Version.lean,
//! src/lake/Lake/Config/Dependency.lean; Copyright Mac Malone, Apache 2.0): a requirement's
//! `version` (spec 031 FR53), parsed with Lake's messages and tested against Reservoir's versions.

use super::std_ver::StdVer;

/// `ComparatorOp`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Op {
    Lt,
    Le,
    Gt,
    Ge,
    Eq,
    Ne,
}

/// `VerComparator`: a version, an operator, and whether suffixed versions are compared in full.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Comparator {
    pub ver: StdVer,
    pub op: Op,
    pub include_suffixes: bool,
}

impl Comparator {
    /// `VerComparator.wild` (`≥0.0.0`).
    fn wild() -> Comparator {
        Comparator {
            ver: std_ver((0, 0, 0), ""),
            op: Op::Ge,
            include_suffixes: false,
        }
    }

    /// `VerComparator.test`.
    pub fn test(&self, ver: &StdVer) -> bool {
        use std::cmp::Ordering::*;
        let full = |o: std::cmp::Ordering| match self.op {
            Op::Lt => o == Less,
            Op::Le => o != Greater,
            Op::Gt => o == Greater,
            Op::Ge => o != Less,
            Op::Eq => o == Equal,
            Op::Ne => o != Equal,
        };
        if self.include_suffixes {
            return full(ver.cmp(&self.ver));
        }
        match (self.ver.special.as_str(), ver.special.as_str()) {
            (_, "") => full(ver.cmp(&self.ver)),
            ("", _) => false,
            (sd, vd) => self.ver.core == ver.core && full(vd.cmp(sd)),
        }
    }
}

/// `VerRange`: its text and its clauses (any clause all of whose comparators hold).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerRange {
    pub text: String,
    pub clauses: Vec<Vec<Comparator>>,
}

impl VerRange {
    /// `VerRange.test`.
    pub fn test(&self, ver: &StdVer) -> bool {
        self.clauses
            .iter()
            .any(|c| c.iter().all(|cmp| cmp.test(ver)))
    }
}

/// `InputVer` beyond `none`: a Git revision (`git#<rev>`) or a version range.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum InputVer {
    Git(String),
    Ver(VerRange),
}

/// `InputVer.parse`.
pub fn parse_input_ver(s: &str) -> Result<InputVer, String> {
    match s.strip_prefix("git#") {
        Some(rev) => Ok(InputVer::Git(rev.to_string())),
        None => parse(s).map(InputVer::Ver),
    }
}

fn std_ver(core: (u64, u64, u64), special: &str) -> StdVer {
    StdVer {
        core,
        special: special.to_string(),
    }
}

/// `Char.isAlphanum` (ASCII letters and digits).
fn alnum(c: char) -> bool {
    c.is_ascii_alphanumeric()
}

/// `Char.isWhitespace`.
fn white(c: char) -> bool {
    matches!(c, ' ' | '\t' | '\r' | '\n')
}

/// The parser's state: the text and the position (`EStateM String s.Pos`).
struct P<'a> {
    s: &'a str,
    i: usize,
}

type R<T> = Result<T, String>;

impl<'a> P<'a> {
    fn peek(&self) -> Option<char> {
        self.s[self.i..].chars().next()
    }

    /// `parseVerComponents`: `.`-separated components of alphanumerics or `*`.
    fn components(&mut self) -> Vec<&'a str> {
        let mut cs = Vec::new();
        let mut start = self.i;
        while let Some(c) = self.peek() {
            if c == '.' {
                cs.push(&self.s[start..self.i]);
                self.i += 1;
                start = self.i;
            } else if alnum(c) || c == '*' {
                self.i += c.len_utf8();
            } else {
                break;
            }
        }
        cs.push(&self.s[start..self.i]);
        cs
    }

    /// `parseSpecialDescr?`: a `-` suffix up to whitespace.
    fn special_descr_q(&mut self) -> Option<&'a str> {
        if self.peek() != Some('-') {
            return None;
        }
        self.i += 1;
        let start = self.i;
        while let Some(c) = self.peek() {
            if white(c) {
                break;
            }
            self.i += c.len_utf8();
        }
        Some(&self.s[start..self.i])
    }

    /// `parseSpecialDescr`: as `parseSpecialDescr?`, empty without one, an error when empty.
    fn special_descr(&mut self) -> R<&'a str> {
        match self.special_descr_q() {
            None => Ok(""),
            Some("") => Err("invalid version: '-' suffix cannot be empty".into()),
            Some(d) => Ok(d),
        }
    }

    /// `SemVerCore.parseM`.
    fn sem_ver_core(&mut self) -> R<(u64, u64, u64)> {
        let cs = self.components();
        let core = || -> R<(u64, u64, u64)> {
            if cs.len() != 3 {
                return Err(format!(
                    "incorrect number of components: got {}, expected 3",
                    cs.len()
                ));
            }
            Ok((
                ver_nat("major", cs[0])?,
                ver_nat("minor", cs[1])?,
                ver_nat("patch", cs[2])?,
            ))
        };
        core().map_err(|e| format!("invalid version core: {e}"))
    }

    /// `ComparatorOp.parseM`: the longest operator at the position.
    fn op(&mut self) -> R<Op> {
        const OPS: [(&str, Op); 9] = [
            ("<=", Op::Le),
            (">=", Op::Ge),
            ("!=", Op::Ne),
            ("<", Op::Lt),
            ("≤", Op::Le),
            (">", Op::Gt),
            ("≥", Op::Ge),
            ("=", Op::Eq),
            ("≠", Op::Ne),
        ];
        let rest = &self.s[self.i..];
        match OPS.iter().find(|(tk, _)| rest.starts_with(tk)) {
            Some((tk, op)) => {
                self.i += tk.len();
                Ok(*op)
            }
            None => Err("expected comparison operator".into()),
        }
    }

    /// `VerComparator.parseM`.
    fn comparator(&mut self) -> R<Comparator> {
        let ini = self.i;
        let op = self.op()?;
        if self.i == self.s.len() {
            return Err(format!(
                "invalid comparison: expected version after `{}`",
                &self.s[ini..]
            ));
        }
        let core = self.sem_ver_core()?;
        Ok(match self.special_descr_q() {
            Some("") => Comparator {
                ver: std_ver(core, ""),
                op,
                include_suffixes: true,
            },
            Some(d) => Comparator {
                ver: std_ver(core, d),
                op,
                include_suffixes: false,
            },
            None => Comparator {
                ver: std_ver(core, ""),
                op,
                include_suffixes: false,
            },
        })
    }

    /// `parseWild`.
    fn wild(&mut self, ands: &mut Vec<Comparator>) -> R<()> {
        #[derive(Clone, Copy)]
        enum C {
            None,
            Wild,
            Nat(u64),
        }
        let cs = self.components();
        let comp = |what: &str, s: Option<&&str>| -> R<C> {
            let Some(s) = s else { return Ok(C::None) };
            if matches!(*s, "x" | "X" | "*") {
                return Ok(C::Wild);
            }
            match to_nat(s) {
                Some(n) => Ok(C::Nat(n)),
                None => Err(format!(
                    "invalid {what} version: expected numeral or wildcard, got '{s}'"
                )),
            }
        };
        let major = comp("major", cs.first())?;
        let minor = comp("minor", cs.get(1))?;
        let patch = comp("patch", cs.get(2))?;
        if self.peek() == Some('-') {
            return Err("invalid wildcard range: wildcard versions do not support suffixes".into());
        }
        if cs.len() > 3 {
            return Err(format!(
                "invalid wildcard range: incorrect number of components: got {}, expected 1-3",
                cs.len()
            ));
        }
        match (major, minor, patch) {
            (C::Nat(maj), C::Nat(min), C::Wild) => {
                append_range(ands, (maj, min, 0), (maj, min + 1, 0), "")
            }
            (C::Wild, _, C::Nat(_)) | (_, C::Wild, C::Nat(_)) => {
                return Err(
                    "invalid patch version: components after a wildcard must be wildcards".into(),
                );
            }
            (C::Wild, C::Nat(_), _) => {
                return Err(
                    "invalid minor version: components after a wildcard must be wildcards".into(),
                );
            }
            (C::Nat(maj), C::Wild, _) => append_range(ands, (maj, 0, 0), (maj + 1, 0, 0), ""),
            (C::Nat(_), _, _) => {
                return Err("invalid version range: bare versions are not supported; if you want to pin a specific version, use '=' before the full version; otherwise, use '≥' to support it and future versions".into());
            }
            _ => ands.push(Comparator::wild()),
        }
        Ok(())
    }

    /// `parseCaret`, after the `^`.
    fn caret(&mut self, ands: &mut Vec<Comparator>) -> R<()> {
        let cs = self.components();
        let sd = self.special_descr()?;
        match cs.len() {
            1 => {
                let maj = ver_nat("major", cs[0])?;
                append_range(ands, (maj, 0, 0), (maj + 1, 0, 0), sd);
            }
            2 => {
                let maj = ver_nat("major", cs[0])?;
                let min = ver_nat("minor", cs[1])?;
                let max = if maj == 0 {
                    (0, min + 1, 0)
                } else {
                    (maj + 1, 0, 0)
                };
                append_range(ands, (maj, min, 0), max, sd);
            }
            3 => {
                let maj = ver_nat("major", cs[0])?;
                let min = ver_nat("minor", cs[1])?;
                let pat = ver_nat("patch", cs[2])?;
                let max = if maj == 0 {
                    if min == 0 {
                        if pat == 0 && sd.is_empty() {
                            return Err(
                                "invalid caret range: `^0.0.0` is degenerate; use `=0.0.0` instead"
                                    .into(),
                            );
                        }
                        (0, 0, pat + 1)
                    } else {
                        (0, min + 1, 0)
                    }
                } else {
                    (maj + 1, 0, 0)
                };
                append_range(ands, (maj, min, pat), max, sd);
            }
            n => {
                return Err(format!(
                    "invalid caret range: incorrect number of components: got {n}, expected 1-3"
                ));
            }
        }
        Ok(())
    }

    /// `parseTilde`, after the `~`.
    fn tilde(&mut self, ands: &mut Vec<Comparator>) -> R<()> {
        let cs = self.components();
        let sd = self.special_descr()?;
        match cs.len() {
            1 => {
                let maj = ver_nat("major", cs[0])?;
                append_range(ands, (maj, 0, 0), (maj + 1, 0, 0), sd);
            }
            2 => {
                let maj = ver_nat("major", cs[0])?;
                let min = ver_nat("minor", cs[1])?;
                append_range(ands, (maj, min, 0), (maj, min + 1, 0), sd);
            }
            3 => {
                let maj = ver_nat("major", cs[0])?;
                let min = ver_nat("minor", cs[1])?;
                let pat = ver_nat("patch", cs[2])?;
                append_range(ands, (maj, min, pat), (maj, min + 1, 0), sd);
            }
            n => {
                return Err(format!(
                    "invalid tilde range: incorrect number of components: got {n}, expected 1-3"
                ));
            }
        }
        Ok(())
    }
}

/// `appendRange ands minVer maxVer specialDescr`: `≥minVer-specialDescr` and `<maxVer` (suffixes
/// included).
fn append_range(
    ands: &mut Vec<Comparator>,
    min: (u64, u64, u64),
    max: (u64, u64, u64),
    special: &str,
) {
    ands.push(Comparator {
        ver: std_ver(min, special),
        op: Op::Ge,
        include_suffixes: false,
    });
    ands.push(Comparator {
        ver: std_ver(max, ""),
        op: Op::Lt,
        include_suffixes: true,
    });
}

/// `String.Slice.toNat?`: digits with single `_` separators.
fn to_nat(s: &str) -> Option<u64> {
    if !crate::lake::toml::decode::is_nat(s) {
        return None;
    }
    s.replace('_', "").parse().ok()
}

/// `parseVerNat what s`.
fn ver_nat(what: &str, s: &str) -> R<u64> {
    to_nat(s).ok_or_else(|| format!("invalid {what} version: expected numeral, got '{s}'"))
}

/// `VerRange.parse`: the range, or Lake's message.
pub fn parse(s: &str) -> Result<VerRange, String> {
    let mut p = P { s, i: 0 };
    let mut ors: Vec<Vec<Comparator>> = Vec::new();
    let mut ands: Vec<Comparator> = Vec::new();
    let mut needs_range = true;
    loop {
        let Some(c) = p.peek() else {
            if needs_range || ands.is_empty() {
                return Err("expected version range".into());
            }
            ors.push(ands);
            break;
        };
        if alnum(c) || c == '*' {
            p.wild(&mut ands)?;
            needs_range = false;
        } else if c == '^' {
            p.i += 1;
            if p.i == s.len() {
                return Err("invalid caret range: expected version after `^`".into());
            }
            p.caret(&mut ands)?;
            needs_range = false;
        } else if c == '~' {
            p.i += 1;
            if p.i == s.len() {
                return Err("invalid tilde range: expected version after `~`".into());
            }
            p.tilde(&mut ands)?;
            needs_range = false;
        } else if white(c) {
            p.i += 1;
        } else if c == ',' {
            if needs_range {
                return Err("expected version range".into());
            }
            p.i += 1;
            needs_range = true;
        } else if c == '|' {
            p.i += 1;
            if p.peek() != Some('|') {
                return Err("expected '|' after first '|'".into());
            }
            if ands.is_empty() {
                return Err("expected version range".into());
            }
            ors.push(std::mem::take(&mut ands));
            p.i += 1;
            needs_range = true;
        } else {
            ands.push(p.comparator()?);
            needs_range = false;
        }
    }
    Ok(VerRange {
        text: s.to_string(),
        clauses: ors,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 031 FR53: version ranges select the versions Lake's `VerRange.test` selects, and fail
    /// with Lake's messages: every expectation is stock Lean v4.36.0's Lake (`VerRange.parse`,
    /// `VerRange.test`) on the same input: wildcards, carets, tildes, ASCII and Unicode
    /// comparators, `,` conjunctions and `||` alternatives, and suffixed versions.
    #[test]
    fn version_ranges_parse_and_test_as_lakes() {
        let tests: [(&str, &str, bool); 30] = [
            ("^1.2", "1.9.0", true),
            ("^1.2", "2.0.0", false),
            ("^1.2", "1.1.9", false),
            ("^0.2", "0.2.5", true),
            ("^0.2", "0.3.0", false),
            ("^0.0.3", "0.0.3", true),
            ("^0.0.3", "0.0.4", false),
            ("~1.2.3", "1.2.9", true),
            ("~1.2.3", "1.3.0", false),
            ("1.x", "1.5.0", true),
            ("1.x", "2.0.0", false),
            ("1.2.*", "1.2.7", true),
            ("1.2.*", "1.3.0", false),
            ("*", "3.0.0", true),
            ("*", "3.0.0-rc1", false),
            (">=1.0.0, <2.0.0", "1.5.0", true),
            (">=1.0.0, <2.0.0", "2.0.0", false),
            ("≥1.0.0 || =0.5.0", "0.5.0", true),
            ("≥1.0.0 || =0.5.0", "0.6.0", false),
            (">=1.0.0-", "1.0.0-rc1", false),
            (">=1.0.0-", "1.0.1-rc1", true),
            (">=1.0.0-rc1", "1.0.0-rc2", true),
            (">=1.0.0-rc1", "1.0.1-rc1", false),
            ("≠1.0.0", "1.0.0", false),
            ("!=1.0.0", "1.0.1", true),
            ("^1.2-rc", "1.2.0-rc2", true),
            ("^1.2-rc", "1.3.0-rc2", false),
            ("x", "0.0.1", true),
            ("<1.0.0  ||  >2.0.0", "3.0.0", true),
            ("<1.0.0  ||  >2.0.0", "1.5.0", false),
        ];
        for (range, ver, want) in tests {
            let r = parse(range).unwrap_or_else(|e| panic!("{range}: {e}"));
            let v = StdVer::parse(ver).expect("a version");
            assert_eq!(r.test(&v), want, "{range} on {ver}");
        }
        let errors: [(&str, &str); 18] = [
            ("", "expected version range"),
            (
                "1.0.0",
                "invalid version range: bare versions are not supported; if you want to pin a specific version, use '=' before the full version; otherwise, use '≥' to support it and future versions",
            ),
            (
                "v1",
                "invalid major version: expected numeral or wildcard, got 'v1'",
            ),
            (
                "^0.0.0",
                "invalid caret range: `^0.0.0` is degenerate; use `=0.0.0` instead",
            ),
            ("^", "invalid caret range: expected version after `^`"),
            (
                "~1.2.3.4",
                "invalid tilde range: incorrect number of components: got 4, expected 1-3",
            ),
            (">=", "invalid comparison: expected version after `>=`"),
            (
                ">=1.x.0",
                "invalid version core: invalid minor version: expected numeral, got 'x'",
            ),
            (
                "1.x-a",
                "invalid wildcard range: wildcard versions do not support suffixes",
            ),
            (
                "x.1",
                "invalid minor version: components after a wildcard must be wildcards",
            ),
            (">=1.0.0 |", "expected '|' after first '|'"),
            (">=1.0.0,", "expected version range"),
            ("@1", "expected comparison operator"),
            (
                "1.x.1",
                "invalid patch version: components after a wildcard must be wildcards",
            ),
            ("^1-", "invalid version: '-' suffix cannot be empty"),
            (
                "1.2.3.4.5",
                "invalid wildcard range: incorrect number of components: got 5, expected 1-3",
            ),
            ("~", "invalid tilde range: expected version after `~`"),
            ("|| >1.0.0", "expected version range"),
        ];
        for (range, want) in errors {
            assert_eq!(parse(range).unwrap_err(), want, "{range}");
        }
        assert_eq!(
            parse_input_ver("git#main"),
            Ok(InputVer::Git("main".into()))
        );
    }
}
