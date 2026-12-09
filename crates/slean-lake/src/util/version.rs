//! Port of Lake's `Lake.Util.Version` (`src/lake/Lake/Util/Version.lean`): semantic version
//! cores and standard versions (`major.minor.patch[-descr]`), their parsers, printing, ordering and
//! equality. The parser monad's inner steps (`parseM`, `parseVerComponents`, ...), the derived
//! `Repr`s and the instances are the original's. Lake code is not under a heartbeat budget.
//!
//! A `SemVerCore` is a structure of three `Nat`s; a `StdVer` holds its `SemVerCore` and the
//! special descriptor string.

#![forbid(unsafe_code)]

use lean_obj::{LString, Nat, Obj, Value};
use lean_types::init::data::ord::basic::Ordering as LeanOrdering;
use lean_types::init::prelude::{Except, ExceptApi};
use std::cmp::Ordering;

/// `String.Slice.toNat?`: decimal digits with single `_` separators between digits, as the
/// little-endian base-2^64 limbs of a number of any size.
pub fn decimal_limbs(s: &[u8]) -> Option<Vec<u64>> {
    let mut last_was_digit = false;
    for &c in s {
        if c == b'_' {
            if !last_was_digit {
                return None;
            }
            last_was_digit = false;
        } else if c.is_ascii_digit() {
            last_was_digit = true;
        } else {
            return None;
        }
    }
    if !last_was_digit {
        return None;
    }
    // Times ten plus each digit.
    let mut limbs: Vec<u64> = vec![0];
    for &c in s.iter().filter(|&&c| c != b'_') {
        let mut carry = u128::from(c - b'0');
        for l in limbs.iter_mut() {
            let v = u128::from(*l) * 10 + carry;
            *l = v as u64;
            carry = v >> 64;
        }
        if carry != 0 {
            limbs.push(carry as u64);
        }
    }
    Some(limbs)
}

/// `String.Slice.toNat?` as a `Nat`.
pub fn decimal_nat(s: &[u8]) -> Option<Nat> {
    decimal_limbs(s).map(|l| Nat::from_limbs(&l))
}

/// `parseVerComponents` from byte `p`: the `.`-separated components made of ASCII letters,
/// digits and `*`, and the position where they end.
fn ver_components(s: &str, mut p: usize) -> (Vec<&str>, usize) {
    let b = s.as_bytes();
    let mut cs = Vec::new();
    let mut ini = p;
    while p < b.len() {
        let c = b[p];
        if c == b'.' {
            cs.push(&s[ini..p]);
            p += 1;
            ini = p;
        } else if c.is_ascii_alphanumeric() || c == b'*' {
            p += 1;
        } else {
            break;
        }
    }
    cs.push(&s[ini..p]);
    (cs, p)
}

/// A version core's numbers, as limbs.
type Core = [Vec<u64>; 3];

/// `SemVerCore.parseM` from byte `p`: three numeric components, or Lake's message.
fn sem_ver_core_at(s: &str, p: usize) -> Result<(Core, usize), String> {
    let (cs, p) = ver_components(s, p);
    let r = if cs.len() == 3 {
        let mut v = Vec::with_capacity(3);
        let mut err = None;
        for (what, c) in ["major", "minor", "patch"].iter().zip(&cs) {
            match decimal_limbs(c.as_bytes()) {
                Some(n) => v.push(n),
                None => {
                    err = Some(format!(
                        "invalid {what} version: expected numeral, got '{c}'"
                    ));
                    break;
                }
            }
        }
        match err {
            Some(e) => Err(e),
            None => Ok(<Core>::try_from(v).expect("three components")),
        }
    } else {
        Err(format!(
            "incorrect number of components: got {}, expected 3",
            cs.len()
        ))
    };
    r.map(|v| (v, p))
        .map_err(|e| format!("invalid version core: {e}"))
}

/// `parseSpecialDescr` at byte `p`: `""` unless a `-` starts the descriptor, which then runs to
/// the next whitespace and must not be empty.
fn special_descr_at(s: &str, p: usize) -> Result<(String, usize), String> {
    let b = s.as_bytes();
    if p >= b.len() || b[p] != b'-' {
        return Ok((String::new(), p));
    }
    let start = p + 1;
    let end = s[start..]
        .char_indices()
        .find(|(_, c)| matches!(c, ' ' | '\t' | '\r' | '\n'))
        .map_or(s.len(), |(i, _)| start + i);
    if end == start {
        return Err("invalid version: '-' suffix cannot be empty".into());
    }
    Ok((s[start..end].to_string(), end))
}

/// `runVerParse`: the whole string must be consumed.
fn run_ver_parse<T>(s: &str, r: Result<(T, usize), String>) -> Result<T, String> {
    let (v, p) = r?;
    if p == s.len() {
        Ok(v)
    } else {
        Err(format!(
            "unexpected characters at end of version: {}",
            &s[p..]
        ))
    }
}

/// A `SemVerCore` object.
fn sem_ver_core(core: Core) -> Obj {
    let [a, b, c] = core.map(|l| Nat::from_limbs(&l).into_obj());
    Obj::new_ctor(0, [a, b, c], 0).finish()
}

/// A `StdVer` object.
fn std_ver(core: Obj, descr: LString) -> Obj {
    Obj::new_ctor(0, [core, descr.into_obj()], 0).finish()
}

fn except(r: Result<Obj, String>) -> Except<LString, Obj> {
    match r {
        Ok(v) => Except::ok(v),
        Err(e) => Except::error(LString::new(&e)),
    }
}

/// `Lake.SemVerCore.parse`.
pub fn sem_ver_core_parse(s: LString) -> Except<LString, Obj> {
    let s = s.as_str();
    except(run_ver_parse(s, sem_ver_core_at(s, 0)).map(sem_ver_core))
}

/// `Lake.StdVer.parse`: a version core and an optional `-descr`.
pub fn std_ver_parse(s: LString) -> Except<LString, Obj> {
    let s = s.as_str();
    let r = sem_ver_core_at(s, 0).and_then(|(core, p)| {
        let (descr, p) = special_descr_at(s, p)?;
        Ok(((core, descr), p))
    });
    except(
        run_ver_parse(s, r).map(|(core, descr)| std_ver(sem_ver_core(core), LString::new(&descr))),
    )
}

/// A version core's numbers.
fn core_fields(v: &Obj) -> [&Nat; 3] {
    let c = v.ctor().expect("a SemVerCore is a structure");
    [0, 1, 2].map(|i| Nat::cast_ref(c.field(i)))
}

/// A standard version's core and descriptor.
fn std_fields(v: &Obj) -> (&Obj, &LString) {
    let c = v.ctor().expect("a StdVer is a structure");
    (c.field(0), LString::cast_ref(c.field(1)))
}

fn core_string(v: &Obj) -> String {
    let [a, b, c] = core_fields(v);
    format!("{a}.{b}.{c}")
}

/// `Lake.SemVerCore.toString`: `major.minor.patch`.
pub fn sem_ver_core_to_string(v: Obj) -> LString {
    LString::new(&core_string(&v))
}

/// `Lake.StdVer.toString`: the core, then `-descr` when there is one.
pub fn std_ver_to_string(v: Obj) -> LString {
    let (core, descr) = std_fields(&v);
    let core = core_string(core);
    LString::new(&if descr.as_str().is_empty() {
        core
    } else {
        format!("{core}-{}", descr.as_str())
    })
}

/// The derived `Ord` of `SemVerCore`: major, minor, then patch.
fn core_cmp(a: &Obj, b: &Obj) -> Ordering {
    let (a, b) = (core_fields(a), core_fields(b));
    a[0].cmp(b[0]).then(a[1].cmp(b[1])).then(a[2].cmp(b[2]))
}

fn lean_ordering(o: Ordering) -> LeanOrdering {
    match o {
        Ordering::Less => LeanOrdering::Lt,
        Ordering::Equal => LeanOrdering::Eq,
        Ordering::Greater => LeanOrdering::Gt,
    }
}

/// `Lake.instOrdSemVerCore.ord`.
pub fn sem_ver_core_ord(a: &Obj, b: &Obj) -> LeanOrdering {
    lean_ordering(core_cmp(a, b))
}

/// `Lake.StdVer.compare`: the cores, then a version without a descriptor after one with, then
/// the descriptors' strings.
pub fn std_ver_compare(a: &Obj, b: &Obj) -> LeanOrdering {
    let ((ca, da), (cb, db)) = (std_fields(a), std_fields(b));
    lean_ordering(core_cmp(ca, cb).then_with(|| {
        match (da.as_str().is_empty(), db.as_str().is_empty()) {
            (true, true) => Ordering::Equal,
            (false, true) => Ordering::Less,
            (true, false) => Ordering::Greater,
            (false, false) => da.as_bytes().cmp(db.as_bytes()),
        }
    }))
}

/// `Lake.instDecidableEqSemVerCore.decEq`.
pub fn sem_ver_core_dec_eq(a: &Obj, b: &Obj) -> bool {
    core_cmp(a, b).is_eq()
}

/// `Lake.instDecidableEqSemVerCore`.
pub fn inst_decidable_eq_sem_ver_core(a: &Obj, b: &Obj) -> bool {
    core_cmp(a, b).is_eq()
}

/// `Lake.instDecidableEqStdVer`: equal cores and descriptors.
pub fn inst_decidable_eq_std_ver(a: &Obj, b: &Obj) -> bool {
    let ((ca, da), (cb, db)) = (std_fields(a), std_fields(b));
    core_cmp(ca, cb).is_eq() && da.as_bytes() == db.as_bytes()
}

/// `Lake.StdVer.ofSemVerCore`: no descriptor.
pub fn of_sem_ver_core(core: Obj) -> Obj {
    std_ver(core, LString::new(""))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn versions_parse_as_lake_parses_them() {
        let core = |s: &str| run_ver_parse(s, sem_ver_core_at(s, 0));
        assert_eq!(core("4.36.0"), Ok([vec![4], vec![36], vec![0]]));
        assert_eq!(
            core("4.36"),
            Err("invalid version core: incorrect number of components: got 2, expected 3".into())
        );
        assert_eq!(
            core("4.x.0"),
            Err("invalid version core: invalid minor version: expected numeral, got 'x'".into())
        );
        assert_eq!(
            core("1.2.3 "),
            Err("unexpected characters at end of version:  ".into())
        );
        assert_eq!(special_descr_at("1.2.3-rc1", 5), Ok(("rc1".into(), 9)));
        assert_eq!(
            special_descr_at("1.2.3-", 5),
            Err("invalid version: '-' suffix cannot be empty".into())
        );
        assert_eq!(decimal_limbs(b"18446744073709551616"), Some(vec![0, 1]));
        assert_eq!(decimal_limbs(b"1_0"), Some(vec![10]));
        assert!(decimal_limbs(b"_1").is_none() && decimal_limbs(b"").is_none());
    }
}
