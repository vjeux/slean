//! Port of Lake's `Lake.Util.Date` (`src/lake/Lake/Util/Date.lean`): calendar dates (`YYYY-MM-DD`).
//! A `Date` is a structure of three `Nat`s (year, month, day), of any size (as in Lean: a date
//! string's numbers are read whole); the derived `Repr` and `DecidableEq` and the instances are
//! the original's. Lake code is not under a heartbeat budget.

#![forbid(unsafe_code)]

use lean_obj::{LString, Nat, Obj, Value};
use lean_types::Option;
use lean_types::containers::OptionApi;
use lean_types::init::data::ord::basic::Ordering;
use lean_types::init::prelude::{Except, ExceptApi};
use lean_types::lean::data::json::basic::{Json, JsonApi, JsonView};

/// `maxDay y m`: 29 or 28 for February (leap years), else 30/31 alternating, switching at August.
pub fn max_day(y: u64, m: u64) -> u64 {
    if m == 2 {
        if y % 4 == 0 && (y % 100 != 0 || y % 400 == 0) {
            29
        } else {
            28
        }
    } else if m <= 7 {
        30 + m % 2
    } else {
        31 - m % 2
    }
}

/// `ofValid? y m d`: the date when the month is 1–12 and the day 1–`maxDay`.
pub fn valid(y: u64, m: u64, d: u64) -> bool {
    (1..=12).contains(&m) && d >= 1 && d <= max_day(y, m)
}

fn nat(n: u64) -> Nat {
    Nat::from_u64(n)
}

/// `Lake.Date.maxDay` on numbers of any size: the leap-year test on the year's residues, the
/// month's parity.
#[lean_obj::lean_export("Lake.Date.maxDay", boxed)]
pub fn max_day_port(y: &Nat, m: &Nat) -> Nat {
    if let (Some(y), Some(m)) = (y.to_u64(), m.to_u64()) {
        return nat(max_day(y, m));
    }
    if *m == nat(2) {
        let divides = |k: u64| y.modulo(&nat(k)).is_zero();
        nat(if divides(4) && (!divides(100) || divides(400)) {
            29
        } else {
            28
        })
    } else if *m <= nat(7) {
        nat(30).add(&m.modulo(&nat(2)))
    } else {
        nat(31).sub(&m.modulo(&nat(2)))
    }
}

/// The `Date` structure's object.
fn date(y: Nat, m: Nat, d: Nat) -> Obj {
    Obj::new_ctor(0, [y.into_obj(), m.into_obj(), d.into_obj()], 0).finish()
}

/// `Lake.Date.ofValid?`: `1 ≤ month ≤ 12` and `1 ≤ day ≤ maxDay year month`, on numbers of any
/// size.
#[lean_obj::lean_export("Lake.Date.ofValid?")]
pub fn of_valid_q(y: Nat, m: Nat, d: Nat) -> Option<Obj> {
    let ok = nat(1) <= m && m <= nat(12) && nat(1) <= d && d <= max_day_port(&y, &m);
    Option::from_option(ok.then(|| date(y, m, d)))
}

/// `String.toNat?` (`Slice.isNat` and its fold): decimal digits with single `_` separators
/// between digits, of any size.
fn to_nat(s: &[u8]) -> std::option::Option<Nat> {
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
    let digits = s.iter().filter(|&&c| c != b'_');
    // In a `u64` while it fits, then as a `Nat`.
    let mut small: u64 = 0;
    let mut big: std::option::Option<Nat> = None;
    let ten = nat(10);
    for &c in digits {
        let digit = u64::from(c - b'0');
        big = match big {
            Some(n) => Some(n.mul(&ten).add(&nat(digit))),
            None => match small.checked_mul(10).and_then(|n| n.checked_add(digit)) {
                Some(n) => {
                    small = n;
                    None
                }
                None => Some(nat(small).mul(&ten).add(&nat(digit))),
            },
        };
    }
    Some(big.unwrap_or_else(|| nat(small)))
}

/// `Lake.Date.ofString?`: three `-`-separated decimal numbers forming a valid date.
#[lean_obj::lean_export("Lake.Date.ofString?")]
pub fn of_string_q(t: LString) -> Option<Obj> {
    let parts: Vec<&[u8]> = t.as_bytes().split(|&c| c == b'-').collect();
    let [y, m, d] = parts.as_slice() else {
        return Option::none();
    };
    match (to_nat(y), to_nat(m), to_nat(d)) {
        (Some(y), Some(m), Some(d)) => of_valid_q(y, m, d),
        _ => Option::none(),
    }
}

/// A date's fields.
fn fields(d: &Obj) -> [&Nat; 3] {
    let c = d.ctor().expect("a Date is a structure");
    [0, 1, 2].map(|i| Nat::cast_ref(c.field(i)))
}

/// `Date.toString` on a date: `YYYY-MM-DD`, each number zero-padded (`zpad`) to at least 4, 2
/// and 2 digits.
fn date_string(d: &Obj) -> String {
    let [y, m, dd] = fields(d);
    let pad = |n: &Nat, len: usize| format!("{:0>len$}", n.to_string());
    format!("{}-{}-{}", pad(y, 4), pad(m, 2), pad(dd, 2))
}

/// `Lake.Date.toString`.
#[lean_obj::lean_export("Lake.Date.toString", boxed)]
pub fn to_string_port(d: &Obj) -> LString {
    LString::new(&date_string(d))
}

/// `Lake.Date.toJson`: the date's string.
#[lean_obj::lean_export("Lake.Date.toJson", boxed)]
pub fn to_json(d: &Obj) -> Json {
    Json::str(LString::new(&date_string(d)))
}

/// `Lake.Date.fromJson?`: a JSON string holding a valid date, else `expected date`.
#[lean_obj::lean_export("Lake.Date.fromJson?")]
pub fn from_json_q(j: Json) -> Except<LString, Obj> {
    let s = match j.view() {
        JsonView::Str { s } => Some(s.clone()),
        _ => None,
    };
    match s.map(of_string_q).and_then(|d| d.get().cloned()) {
        Some(d) => Except::ok(d),
        None => Except::error(LString::new("expected date")),
    }
}

/// The derived `Ord`: years, then months, then days.
pub fn ord(a: &Obj, b: &Obj) -> Ordering {
    let (a, b) = (fields(a), fields(b));
    match a
        .iter()
        .zip(b.iter())
        .map(|(x, y)| x.cmp(y))
        .find(|o| o.is_ne())
    {
        Some(std::cmp::Ordering::Less) => Ordering::Lt,
        Some(std::cmp::Ordering::Greater) => Ordering::Gt,
        _ => Ordering::Eq,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn days_and_validity() {
        assert_eq!(max_day(2024, 2), 29);
        assert_eq!(max_day(1900, 2), 28);
        assert_eq!(max_day(2000, 2), 29);
        assert_eq!(
            (1..=12).map(|m| max_day(2023, m)).collect::<Vec<_>>(),
            [31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31]
        );
        assert!(
            valid(2026, 12, 31) && !valid(2026, 13, 1) && !valid(2026, 4, 31) && !valid(2026, 1, 0)
        );
    }

    #[test]
    fn numbers_as_string_to_nat_reads_them() {
        let small = |s: &[u8]| to_nat(s).map(|n| n.to_u64());
        assert_eq!(small(b"2026"), Some(Some(2026)));
        assert_eq!(small(b"1_000"), Some(Some(1000)));
        assert_eq!(small(b"_1"), None);
        assert_eq!(small(b"1_"), None);
        assert_eq!(small(b"1__0"), None);
        assert_eq!(small(b""), None);
        assert_eq!(small(b"12a"), None);
        assert_eq!(small(b"18446744073709551615"), Some(Some(u64::MAX)));
    }
}

// ----- The module's instances, built in Rust (spec 002 FR16): each class instance of a method
// is the closure over the method's exported symbol (the shape compiled code builds).

lean_obj::import! {
    pap fn from_json_pap() -> lean_obj::closure::Closure = "l_Lake_Date_fromJson_x3f" / 1;
    pap fn to_json_pap() -> lean_obj::closure::Closure = "l_Lake_Date_toJson___boxed" / 1;
    pap fn to_string_pap() -> lean_obj::closure::Closure = "l_Lake_Date_toString___boxed" / 1;
    pap fn max_pap() -> lean_obj::closure::Closure = "l_Lake_Date_instMax___lam__0___boxed" / 2;
    pap fn min_pap() -> lean_obj::closure::Closure = "l_Lake_Date_instMin___lam__0___boxed" / 2;
    pap fn ord_pap() -> lean_obj::closure::Closure = "l_Lake_instOrdDate_ord___boxed" / 2;
    pap fn repr_pap() -> lean_obj::closure::Closure = "l_Lake_instReprDate_repr___boxed" / 2;
}

/// `Lake.Date.instFromJson`: `⟨Date.fromJson?⟩`.
#[lean_obj::lean_export("Lake.Date.instFromJson", module = "Lake.Util.Date")]
pub fn inst_from_json() -> Obj {
    from_json_pap().into_obj()
}

/// `Lake.Date.instToJson`: `⟨Date.toJson⟩`.
#[lean_obj::lean_export("Lake.Date.instToJson", module = "Lake.Util.Date")]
pub fn inst_to_json() -> Obj {
    to_json_pap().into_obj()
}

/// `Lake.Date.instToString`: `⟨Date.toString⟩`.
#[lean_obj::lean_export("Lake.Date.instToString", module = "Lake.Util.Date")]
pub fn inst_to_string() -> Obj {
    to_string_pap().into_obj()
}

/// `Lake.Date.instMax`: `maxOfLe` over `leOfOrd`.
#[lean_obj::lean_export("Lake.Date.instMax", module = "Lake.Util.Date")]
pub fn inst_max() -> Obj {
    max_pap().into_obj()
}

/// `Lake.Date.instMin`: `minOfLe` over `leOfOrd`.
#[lean_obj::lean_export("Lake.Date.instMin", module = "Lake.Util.Date")]
pub fn inst_min() -> Obj {
    min_pap().into_obj()
}

/// `Lake.instOrdDate`: the derived `⟨ord⟩`.
pub fn inst_ord() -> Obj {
    ord_pap().into_obj()
}

/// `Lake.instReprDate`: the derived `⟨repr⟩`.
pub fn inst_repr() -> Obj {
    repr_pap().into_obj()
}

/// `Lake.instInhabitedDate.default` and `Lake.instInhabitedDate`: `⟨0, 0, 0⟩`.
pub fn inst_inhabited_default() -> Obj {
    let z = || Nat::from_u64(0).into_obj();
    Obj::new_ctor(0, [z(), z(), z()], 0).finish()
}

/// `Lake.Date.instLE` and `Lake.Date.instLT`: `leOfOrd`/`ltOfOrd`, a structure of a proof
/// (nothing at run time).
#[lean_obj::lean_export("Lake.Date.instLT", module = "Lake.Util.Date")]
#[lean_obj::lean_export("Lake.Date.instLE", module = "Lake.Util.Date")]
pub fn inst_le() -> Obj {
    Obj::boxed(0)
}

// ----- The instances' lambdas (the closures' code, exported for the instance paps).

/// `Lake.Date.instMax._lam_0`: `maxOfLe` over `leOfOrd` (`a` if `a > b`, else `b`).
#[lean_obj::lean_export("Lake.Date.instMax._lam_0", boxed)]
pub fn inst_max_lam_0(a: &Obj, b: &Obj) -> Obj {
    if matches!(ord(a, b), Ordering::Gt) {
        a.clone()
    } else {
        b.clone()
    }
}

/// `Lake.Date.instMin._lam_0`: `minOfLe` over `leOfOrd` (`b` if `a > b`, else `a`).
#[lean_obj::lean_export("Lake.Date.instMin._lam_0", boxed)]
pub fn inst_min_lam_0(a: &Obj, b: &Obj) -> Obj {
    if matches!(ord(a, b), Ordering::Gt) {
        b.clone()
    } else {
        a.clone()
    }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "date/derived.rs"]
pub mod derived;
