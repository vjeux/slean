//! Port of Lake's `Lake.Util.Date` (`src/lake/Lake/Util/Date.lean`): calendar dates (`YYYY-MM-DD`).
//! A `Date` is a structure of three `Nat`s (year, month, day). Numbers beyond a `u64` go to the
//! compiled original (export!'s `originals`); the derived `Repr` and `DecidableEq` and the
//! instances are the original's. Lake code is not under a heartbeat budget.

#![forbid(unsafe_code)]

use crate::exports::lake_util_date::originals as orig;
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

/// `Lake.Date.maxDay`.
pub fn max_day_port(y: &Nat, m: &Nat) -> Nat {
    match (y.to_u64(), m.to_u64()) {
        (Some(y), Some(m)) => Nat::from_u64(max_day(y, m)),
        _ => orig::max_day_port(y, m),
    }
}

/// The `Date` structure's object.
fn date(y: Nat, m: Nat, d: Nat) -> Obj {
    Obj::new_ctor(0, [y.into_obj(), m.into_obj(), d.into_obj()], 0).finish()
}

/// `Lake.Date.ofValid?`.
pub fn of_valid_q(y: Nat, m: Nat, d: Nat) -> Option<Obj> {
    match (y.to_u64(), m.to_u64(), d.to_u64()) {
        (Some(yv), Some(mv), Some(dv)) => {
            Option::from_option(valid(yv, mv, dv).then(|| date(y, m, d)))
        }
        _ => orig::of_valid_q(y, m, d),
    }
}

/// `String.toNat?` (`Slice.isNat` and its fold): decimal digits with single `_` separators
/// between digits, as a `u64`; `Err(())` when the number does not fit one.
fn to_nat(s: &[u8]) -> std::result::Result<std::option::Option<u64>, ()> {
    let mut last_was_digit = false;
    for &c in s {
        if c == b'_' {
            if !last_was_digit {
                return Ok(None);
            }
            last_was_digit = false;
        } else if c.is_ascii_digit() {
            last_was_digit = true;
        } else {
            return Ok(None);
        }
    }
    if !last_was_digit {
        return Ok(None);
    }
    let mut n: u64 = 0;
    for &c in s.iter().filter(|&&c| c != b'_') {
        n = n
            .checked_mul(10)
            .and_then(|n| n.checked_add(u64::from(c - b'0')))
            .ok_or(())?;
    }
    Ok(Some(n))
}

/// `Lake.Date.ofString?`: three `-`-separated decimal numbers forming a valid date.
pub fn of_string_q(t: LString) -> Option<Obj> {
    // `Ok(None)`: not a date; `Err(())`: a number beyond a `u64`.
    let parsed: std::result::Result<std::option::Option<[u64; 3]>, ()> = (|| {
        let parts: Vec<&[u8]> = t.as_bytes().split(|&c| c == b'-').collect();
        let [y, m, d] = parts.as_slice() else {
            return Ok(None);
        };
        let mut nums = [0u64; 3];
        for (i, p) in [y, m, d].into_iter().enumerate() {
            match to_nat(p)? {
                Some(n) => nums[i] = n,
                None => return Ok(None),
            }
        }
        Ok(Some(nums))
    })();
    match parsed {
        Ok(Some([y, m, d])) => Option::from_option(
            valid(y, m, d).then(|| date(Nat::from_u64(y), Nat::from_u64(m), Nat::from_u64(d))),
        ),
        Ok(None) => Option::none(),
        Err(()) => orig::of_string_q(t),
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
pub fn to_string_port(d: Obj) -> LString {
    LString::new(&date_string(&d))
}

/// `Lake.Date.toJson`: the date's string.
pub fn to_json(d: Obj) -> Json {
    Json::str(LString::new(&date_string(&d)))
}

/// `Lake.Date.fromJson?`: a JSON string holding a valid date, else `expected date`.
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
        assert_eq!(to_nat(b"2026"), Ok(Some(2026)));
        assert_eq!(to_nat(b"1_000"), Ok(Some(1000)));
        assert_eq!(to_nat(b"_1"), Ok(None));
        assert_eq!(to_nat(b"1_"), Ok(None));
        assert_eq!(to_nat(b"1__0"), Ok(None));
        assert_eq!(to_nat(b""), Ok(None));
        assert_eq!(to_nat(b"12a"), Ok(None));
        assert_eq!(to_nat(b"99999999999999999999"), Err(()));
    }
}

// ----- The module's instances, built in Rust (spec 002 FR16): each class instance of a method
// is the closure over the method's exported symbol (the shape compiled code builds).

lean_obj::import! {
    pap fn from_json_pap() -> lean_obj::closure::Closure = "l_Lake_Date_fromJson_x3f" / 1;
    pap fn to_json_pap() -> lean_obj::closure::Closure = "l_Lake_Date_toJson" / 1;
    pap fn to_string_pap() -> lean_obj::closure::Closure = "l_Lake_Date_toString" / 1;
    pap fn max_pap() -> lean_obj::closure::Closure = "l_Lake_Date_instMax___lam__0___boxed" / 2;
    pap fn min_pap() -> lean_obj::closure::Closure = "l_Lake_Date_instMin___lam__0___boxed" / 2;
    pap fn ord_pap() -> lean_obj::closure::Closure = "l_Lake_instOrdDate_ord___boxed" / 2;
    pap fn repr_pap() -> lean_obj::closure::Closure = "l_Lake_instReprDate_repr___boxed" / 2;
}

/// `Lake.Date.instFromJson`: `⟨Date.fromJson?⟩`.
pub fn inst_from_json() -> Obj {
    from_json_pap().into_obj()
}

/// `Lake.Date.instToJson`: `⟨Date.toJson⟩`.
pub fn inst_to_json() -> Obj {
    to_json_pap().into_obj()
}

/// `Lake.Date.instToString`: `⟨Date.toString⟩`.
pub fn inst_to_string() -> Obj {
    to_string_pap().into_obj()
}

/// `Lake.Date.instMax`: `maxOfLe` over `leOfOrd`.
pub fn inst_max() -> Obj {
    max_pap().into_obj()
}

/// `Lake.Date.instMin`: `minOfLe` over `leOfOrd`.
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
pub fn inst_le() -> Obj {
    Obj::boxed(0)
}

// ----- The instances' lambdas (the closures' code, exported for the instance paps).

/// `Lake.Date.instMax._lam_0`: `maxOfLe` over `leOfOrd` (`a` if `a > b`, else `b`).
pub fn inst_max_lam_0(a: &Obj, b: &Obj) -> Obj {
    if matches!(ord(a, b), Ordering::Gt) {
        a.clone()
    } else {
        b.clone()
    }
}

/// `Lake.Date.instMin._lam_0`: `minOfLe` over `leOfOrd` (`b` if `a > b`, else `a`).
pub fn inst_min_lam_0(a: &Obj, b: &Obj) -> Obj {
    if matches!(ord(a, b), Ordering::Gt) {
        b.clone()
    } else {
        a.clone()
    }
}
