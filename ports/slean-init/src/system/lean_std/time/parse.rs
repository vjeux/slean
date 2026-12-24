//! Std.Time's parsers (src/Std/Time/Format/Basic.lean: `parseWith` and its helpers, the
//! builder's parser and `GenericFormat.parseBuilder`), over Std.Internal.Parsec.String's input, a
//! string with a byte position in it, with Std.Internal.Parsec's semantics: an alternative is tried
//! only when the one before it failed without consuming input, and errors carry their position.
//! The locale's symbols are read from the format's configuration (`FormatConfig.dateformat`).

use super::super::internal::parsec::string;
use super::exact::{self, Exact};
use super::format::{days_in_month, is_leap};
use lean_obj::closure::Closure;
use lean_obj::{Int, LArray, LString, Nat, Obj, Value as _};
use lean_types::List;
use lean_types::init::core::{Sigma, SigmaApi as _};
use lean_types::init::data::string::defs::StringPos;
use lean_types::init::prelude::{Except, ExceptApi as _};
use lean_types::lean_std::internal::parsec::basic::{
    Error, ErrorApi as _, ParseResult, ParseResultApi as _, ParseResultView,
};
use lean_types::lean_std::time::date::plain_date::{PlainDate, PlainDateApi as _};
use lean_types::lean_std::time::date_time::DateTime;
use lean_types::lean_std::time::date_time::plain_date_time::{
    PlainDateTime, PlainDateTimeApi as _,
};
use lean_types::lean_std::time::format::basic::{
    Awareness, FormatConfig, FormatPart, GenericFormat,
};
use lean_types::lean_std::time::format::modifier::Modifier;
use lean_types::lean_std::time::time::plain_time::{PlainTime, PlainTimeApi as _};
use lean_types::lean_std::time::zoned::time_zone::{Offset, TimeZone, TimeZoneApi as _};

// ----- the parser model

/// A parser's failure: `Std.Internal.Parsec.Error`.
#[derive(Clone, Debug, PartialEq)]
enum PErr {
    Eof,
    Other(String),
}

/// A parser's answer: the position after it and its value, or where it failed and why.
type R<T> = Result<(usize, T), (usize, PErr)>;

fn fail<T>(at: usize, msg: impl Into<String>) -> R<T> {
    Err((at, PErr::Other(msg.into())))
}

/// `p <|> q`: `q` only when `p` failed without consuming input.
fn alt<T>(
    s: &str,
    i: usize,
    p: impl Fn(&str, usize) -> R<T>,
    q: impl Fn(&str, usize) -> R<T>,
) -> R<T> {
    match p(s, i) {
        Err((at, _)) if at == i => q(s, i),
        r => r,
    }
}

/// `optional p`.
fn optional<T>(s: &str, i: usize, p: impl Fn(&str, usize) -> R<T>) -> R<Option<T>> {
    match p(s, i) {
        Ok((j, v)) => Ok((j, Some(v))),
        Err((at, _)) if at == i => Ok((i, None)),
        Err(e) => Err(e),
    }
}

/// `pstring lit`.
fn pstring(s: &str, i: usize, lit: &str) -> R<()> {
    if s.as_bytes()
        .get(i..)
        .is_some_and(|r| r.starts_with(lit.as_bytes()))
    {
        Ok((i + lit.len(), ()))
    } else {
        fail(i, format!("expected: {lit}"))
    }
}

/// `pchar c`.
fn pchar(s: &str, i: usize, c: char) -> R<char> {
    match s.get(i..).and_then(|r| r.chars().next()) {
        None => Err((i, PErr::Eof)),
        Some(d) if d == c => Ok((i + d.len_utf8(), d)),
        Some(_) => fail(i, format!("expected: '{c}'")),
    }
}

/// `satisfy p`.
fn satisfy(s: &str, i: usize, p: impl Fn(char) -> bool) -> R<char> {
    match s.get(i..).and_then(|r| r.chars().next()) {
        None => Err((i, PErr::Eof)),
        Some(d) if p(d) => Ok((i + d.len_utf8(), d)),
        Some(_) => fail(i, "condition not satisfied"),
    }
}

fn digit(s: &str, i: usize) -> R<char> {
    satisfy(s, i, |c| c.is_ascii_digit())
}

/// `exactlyChars p n`.
fn exactly_chars(s: &str, mut i: usize, n: usize, p: impl Fn(&str, usize) -> R<char>) -> R<String> {
    let mut acc = String::new();
    for _ in 0..n {
        let (j, c) = p(s, i)?;
        acc.push(c);
        i = j;
    }
    Ok((i, acc))
}

/// `manyChars p`.
fn many_chars(s: &str, mut i: usize, p: impl Fn(&str, usize) -> R<char>) -> R<String> {
    let mut acc = String::new();
    loop {
        match p(s, i) {
            Ok((j, c)) => {
                acc.push(c);
                i = j;
            }
            Err((at, _)) if at == i => return Ok((i, acc)),
            Err(e) => return Err(e),
        }
    }
}

/// `String.toNat!` of a run of digits (`0` for none: the panic's default).
pub(super) fn to_nat(digits: &str) -> Nat {
    Nat::from_decimal(digits.as_bytes()).unwrap_or_else(|| Nat::small(0))
}

/// `parseNum size`.
fn parse_num_r(s: &str, i: usize, size: usize) -> R<Nat> {
    let (j, d) = exactly_chars(s, i, size, digit)?;
    Ok((j, to_nat(&d)))
}

/// `parseAtLeastNum size`.
fn parse_at_least_num(s: &str, i: usize, size: usize) -> R<Nat> {
    let (j, start) = exactly_chars(s, i, size, digit)?;
    let (k, rest) = many_chars(s, j, digit)?;
    Ok((k, to_nat(&(start + &rest))))
}

/// `parseFlexibleNum size`.
fn parse_flexible_num_r(s: &str, i: usize, size: usize) -> R<Nat> {
    if size == 1 {
        parse_at_least_num(s, i, 1)
    } else {
        parse_num_r(s, i, size)
    }
}

/// `parseFractionNum size pad`.
fn parse_fraction_num(s: &str, i: usize, size: usize, pad: usize) -> R<Nat> {
    let (j, mut d) = exactly_chars(s, i, size, digit)?;
    let len = d.chars().count();
    d.extend(std::iter::repeat_n('0', pad.saturating_sub(len)));
    Ok((j, to_nat(&d)))
}

/// `parseNatToBounded`'s answer for the number `n`: `n` where it's in `lo … hi`, else its message.
fn bounded_nat(n: &Nat, lo: &Nat, hi: &Nat) -> Result<Obj, String> {
    if lo <= n && n <= hi {
        return Ok(n.to_int().into_obj());
    }
    Err(format!(
        "need a natural number in the interval of {lo} to {hi}"
    ))
}

/// `parseNatToBounded`, a date's part between its bounds.
fn bounded(r: R<Nat>, lo: usize, hi: usize) -> R<Obj> {
    let (j, n) = r?;
    match bounded_nat(&n, &Nat::small(lo), &Nat::small(hi)) {
        Ok(n) => Ok((j, n)),
        Err(why) => fail(j, why),
    }
}

/// `parseSigned`'s `optional (pstring "-")`.
fn sign(s: &str, i: usize) -> R<bool> {
    optional(s, i, |s, i| pstring(s, i, "-")).map(|(j, sign)| (j, sign.is_some()))
}

/// `parseSigned`'s answer for the number `n`.
fn signed(minus: bool, n: &Nat) -> Int {
    let n = n.to_int();
    if minus { n.neg() } else { n }
}

/// `parseSigned p`.
fn parse_signed_r(s: &str, i: usize, p: impl Fn(&str, usize) -> R<Nat>) -> R<Obj> {
    let (j, minus) = sign(s, i)?;
    let (k, n) = p(s, j)?;
    Ok((k, signed(minus, &n).into_obj()))
}

/// `parseIdentifier`.
fn parse_identifier(s: &str, i: usize) -> R<Obj> {
    let ok =
        |c: char| c.is_ascii_alphabetic() || c.is_ascii_digit() || matches!(c, '_' | '-' | '/');
    let (j, first) = satisfy(s, i, ok)?;
    let (k, rest) = many_chars(s, j, |s, i| satisfy(s, i, ok))?;
    let mut id = String::from(first);
    id.push_str(&rest);
    Ok((k, LString::new(&id).into_obj()))
}

/// `parseFromSymbols pairs`: the first symbol the input starts with, tried in order.
fn from_symbols(s: &str, i: usize, pairs: &[(String, Obj)]) -> R<Obj> {
    let mut r: R<Obj> = fail(i, "no match");
    for (sym, v) in pairs {
        r = match r {
            Err((at, _)) if at == i => pstring(s, i, sym).map(|(j, ())| (j, v.clone())),
            r => r,
        };
    }
    r
}

/// `Reason` (`toIsoString`'s and `parseOffset`'s): required, absent or optional.
#[derive(Clone, Copy, PartialEq)]
enum Reason {
    Yes,
    No,
    Optional,
}

/// `parseOneOrTwoNum`.
fn one_or_two(s: &str, i: usize) -> R<i64> {
    let (j, first) = digit(s, i)?;
    let (k, second) = optional(s, j, digit)?;
    let f = i64::from(first as u8 - b'0');
    Ok((
        k,
        match second {
            Some(d) => f * 10 + i64::from(d as u8 - b'0'),
            None => f,
        },
    ))
}

/// `parseOffset withMinutes withSeconds withColon`: the offset in seconds.
fn parse_offset(s: &str, i: usize, minutes: Reason, seconds: Reason, colon: bool) -> R<Obj> {
    let (i, sign) = alt(
        s,
        i,
        |s, i| pchar(s, i, '+').map(|(j, _)| (j, 1i64)),
        |s, i| pchar(s, i, '-').map(|(j, _)| (j, -1i64)),
    )?;
    let (i, hours) = one_or_two(s, i)?;
    if !(0..=23).contains(&hours) {
        return fail(
            i,
            format!("invalid hour offset: {hours}. Must be between 0 and 23."),
        );
    }
    let unit = |s: &str, i: usize, reason: Reason| -> R<Option<i64>> {
        let part = |s: &str, i: usize| -> R<i64> {
            let (j, _) = if colon { pchar(s, i, ':')? } else { (i, ':') };
            one_or_two(s, j)
        };
        match reason {
            Reason::Yes => part(s, i).map(|(j, v)| (j, Some(v))),
            Reason::No => Ok((i, None)),
            Reason::Optional => optional(s, i, part),
        }
    };
    let (i, m) = unit(s, i, minutes)?;
    if let Some(m) = m
        && m > 59
    {
        return fail(
            i,
            format!("invalid minute offset: {m}. Must be between 0 and 59."),
        );
    }
    let (i, sec) = unit(s, i, seconds)?;
    if let Some(sec) = sec
        && sec > 59
    {
        return fail(
            i,
            format!("invalid second offset: {sec}. Must be between 0 and 59."),
        );
    }
    let total = hours * 3600 + m.unwrap_or(0) * 60 + sec.unwrap_or(0);
    Ok((i, Int::from_i64(total * sign).into_obj()))
}

// ----- the configuration and the modifier, read from their Lean objects

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a structure").field(i)
}

/// A structure's byte scalar at `offset` of its scalar area.
fn scalar_u8(o: &Obj, offset: usize) -> u8 {
    o.ctor().expect("a structure").u8(offset)
}

/// A locale's symbols (`DateFormatSymbols`), read from the configuration.
struct Symbols<'a>(&'a Obj);

impl Symbols<'_> {
    /// Field `i`: a vector of strings.
    fn strings(&self, i: usize) -> Vec<String> {
        LArray::<LString>::cast_ref(field(self.0, i))
            .iter()
            .map(|s| s.as_str().to_string())
            .collect()
    }

    fn string(&self, i: usize) -> String {
        LString::cast_ref(field(self.0, i)).as_str().to_string()
    }

    /// `DayPeriodSymbols` field `i`: am, pm, noon, midnight.
    fn day_period(&self, i: usize) -> [String; 4] {
        let d = field(self.0, i);
        [0, 1, 2, 3].map(|k| LString::cast_ref(field(d, k)).as_str().to_string())
    }
}

/// `FormatConfig`: whether leap seconds parse, the first day of the week, the symbols.
struct Config<'a> {
    allow_leap_seconds: bool,
    first_day_of_week: u8,
    symbols: Symbols<'a>,
}

fn config(c: &Obj) -> Config<'_> {
    let dateformat = field(c, 0);
    Config {
        allow_leap_seconds: scalar_u8(c, 0) != 0,
        first_day_of_week: scalar_u8(dateformat, 0),
        symbols: Symbols(field(dateformat, 1)),
    }
}

/// `Text`: short, full, narrow, two letters (an enumeration).
const SHORT: u8 = 0;
const FULL: u8 = 1;
const NARROW: u8 = 2;

/// Symbol pairs of an enumeration: `(symbol, tag)` from index `base`.
fn pairs(syms: Vec<String>, tag: impl Fn(usize) -> usize) -> Vec<(String, Obj)> {
    syms.into_iter()
        .enumerate()
        .map(|(i, s)| (s, Obj::boxed(tag(i))))
        .collect()
}

/// Bounded pairs (months, quarters): the ordinal `i + 1`.
fn ordinal_pairs(syms: Vec<String>) -> Vec<(String, Obj)> {
    syms.into_iter()
        .enumerate()
        .map(|(i, s)| (s, Int::from_i64(i as i64 + 1).into_obj()))
        .collect()
}

/// `Number ⊕ Text`: `Ok(padding)` or `Err(text)`.
fn number_or_text(o: &Obj) -> Result<usize, u8> {
    let c = o.ctor().expect("a Sum");
    if c.tag() == 0 {
        Ok(width(Nat::cast_ref(c.field(0))))
    } else {
        Err(c.field(0).unbox().expect("a Text") as u8)
    }
}

/// A width: how many characters a parser reads. A string has fewer than `usize::MAX`, so a width
/// past that reads to where the characters end and fails there, as the number itself would.
fn width(n: &Nat) -> usize {
    n.to_u64().map_or(usize::MAX, |n| n as usize)
}

/// `Year`: any, two digits, four digits, or `extended n`.
enum YearFmt {
    Any,
    Two,
    Four,
    Extended(usize),
}

fn year_fmt(o: &Obj) -> YearFmt {
    match o.unbox() {
        Some(0) => YearFmt::Any,
        Some(1) => YearFmt::Two,
        Some(2) => YearFmt::Four,
        _ => YearFmt::Extended(width(Nat::cast_ref(field(o, 0)))),
    }
}

/// A year's parser: `y` unsigned, `u` and `Y` signed.
fn parse_year(s: &str, i: usize, fmt: &YearFmt, signed: bool) -> R<Obj> {
    let two = |s: &str, i: usize| -> R<Obj> {
        let (j, n) = parse_num_r(s, i, 2)?;
        Ok((j, Int::from_i64(2000).add(&n.to_int()).into_obj()))
    };
    let num = |s: &str, i: usize, n: usize| -> R<Obj> {
        if signed {
            parse_signed_r(s, i, |s, i| parse_num_r(s, i, n))
        } else {
            parse_num_r(s, i, n).map(|(j, v)| (j, v.to_int().into_obj()))
        }
    };
    match fmt {
        YearFmt::Any if signed => parse_signed_r(s, i, |s, i| parse_at_least_num(s, i, 1)),
        YearFmt::Any => parse_at_least_num(s, i, 1).map(|(j, v)| (j, v.to_int().into_obj())),
        YearFmt::Two => two(s, i),
        YearFmt::Four => num(s, i, 4),
        YearFmt::Extended(n) => num(s, i, *n),
    }
}

/// `parseWith config modifier`, run at `i`: the modifier's value (`TypeFormat modifier`).
fn parse_with_r(cfg: &Config, m: &Obj, s: &str, i: usize) -> R<Obj> {
    let c = m.ctor().expect("a Modifier");
    let text = || c.u8(0);
    let padding = || width(Nat::cast_ref(c.field(0)));
    let flex = |lo: usize, hi: usize| bounded(parse_flexible_num_r(s, i, padding()), lo, hi);
    let sy = &cfg.symbols;
    // weekdays from Monday (ordinal 1), as `weekdayPairs` makes them
    let weekdays = |idx: usize| pairs(sy.strings(idx), |k| k);
    match c.tag() {
        // G: eras (`eraOfIndex`: 0 BCE, else CE)
        0 => {
            let idx = match text() {
                FULL => 8,
                NARROW => 9,
                _ => 7,
            };
            from_symbols(s, i, &pairs(sy.strings(idx), |k| usize::from(k != 0)))
        }
        // u, y, Y
        1 => parse_year(s, i, &year_fmt(c.field(0)), true),
        2 => parse_year(s, i, &year_fmt(c.field(0)), false),
        9 => parse_year(s, i, &year_fmt(c.field(0)), true),
        // D: `Sigma.mk true` of a day of a leap year
        3 => {
            let (j, d) = flex(1, 366)?;
            let sigma = Obj::new_ctor(0, [Obj::boxed(1), d], 0).finish();
            Ok((j, sigma))
        }
        // M, L
        4 | 5 => match number_or_text(c.field(0)) {
            Ok(p) => bounded(parse_flexible_num_r(s, i, p), 1, 12),
            Err(FULL) => from_symbols(s, i, &ordinal_pairs(sy.strings(0))),
            Err(NARROW) => from_symbols(s, i, &ordinal_pairs(sy.strings(2))),
            Err(_) => from_symbols(s, i, &ordinal_pairs(sy.strings(1))),
        },
        // d
        6 => flex(1, 31),
        // Q, q
        7 | 8 => match number_or_text(c.field(0)) {
            Ok(p) => bounded(parse_flexible_num_r(s, i, p), 1, 4),
            Err(SHORT) => from_symbols(s, i, &ordinal_pairs(sy.strings(10))),
            Err(FULL) => from_symbols(s, i, &ordinal_pairs(sy.strings(11))),
            Err(_) => from_symbols(s, i, &ordinal_pairs(sy.strings(12))),
        },
        // w, W
        10 => flex(1, 53),
        11 => flex(1, 6),
        // E
        12 => match text() {
            FULL => from_symbols(s, i, &weekdays(3)),
            NARROW => from_symbols(s, i, &weekdays(5)),
            _ => from_symbols(s, i, &weekdays(4)),
        },
        // e, c
        13 | 14 => match number_or_text(c.field(0)) {
            Ok(p) => {
                // (the same bounds and message as `parseNatToBounded`'s)
                let (j, n) = bounded(parse_flexible_num_r(s, i, p), 1, 7)?;
                // the `n`-th day of a week from `first_day_of_week`, both counted from Monday's 0
                let day = exact::bounded(&n) - 1 + i64::from(cfg.first_day_of_week);
                Ok((j, Obj::boxed(day.rem_euclid(7) as usize)))
            }
            Err(SHORT) => from_symbols(s, i, &weekdays(4)),
            Err(FULL) => from_symbols(s, i, &weekdays(3)),
            Err(NARROW) => from_symbols(s, i, &weekdays(5)),
            Err(_) => from_symbols(s, i, &weekdays(6)),
        },
        // F
        15 => flex(1, 5),
        // a: AM, PM
        16 => {
            let (am, pm) = match text() {
                FULL => (15, 16),
                NARROW => (17, 18),
                _ => (13, 14),
            };
            let pairs = [
                (sy.string(am), Obj::boxed(0)),
                (sy.string(pm), Obj::boxed(1)),
            ];
            alt(
                s,
                i,
                |s, i| pstring(s, i, &pairs[0].0).map(|(j, ())| (j, pairs[0].1.clone())),
                |s, i| pstring(s, i, &pairs[1].0).map(|(j, ())| (j, pairs[1].1.clone())),
            )
        }
        // b: midnight, noon, AM, PM (`DayPeriod`: am 0, pm 1, noon 2, midnight 3)
        17 => {
            let idx = match text() {
                FULL => 20,
                NARROW => 21,
                _ => 19,
            };
            let [am, pm, noon, midnight] = sy.day_period(idx);
            let pairs = [
                (midnight, Obj::boxed(3)),
                (noon, Obj::boxed(2)),
                (am, Obj::boxed(0)),
                (pm, Obj::boxed(1)),
            ];
            let mut r: R<Obj> = pstring(s, i, &pairs[0].0).map(|(j, ())| (j, pairs[0].1.clone()));
            for (sym, v) in &pairs[1..] {
                r = match r {
                    Err((at, _)) if at == i => pstring(s, i, sym).map(|(j, ())| (j, v.clone())),
                    r => r,
                };
            }
            r
        }
        // B: `ExtendedDayPeriod` in the symbols' order
        18 => {
            let idx = match text() {
                FULL => 23,
                NARROW => 24,
                _ => 22,
            };
            from_symbols(s, i, &pairs(sy.strings(idx), |k| k))
        }
        // h, K, k, H, m
        19 => flex(1, 12),
        20 => flex(0, 11),
        21 => flex(1, 24),
        22 => flex(0, 23),
        23 => flex(0, 59),
        // s: 0 … 60 with leap seconds, else 0 … 59
        24 => flex(0, if cfg.allow_leap_seconds { 60 } else { 59 }),
        // S: nanoseconds, or a fraction of `n` digits padded to 9
        25 => {
            let f = c.field(0);
            match f.unbox() {
                Some(0) => bounded(parse_flexible_num_r(s, i, 9), 0, 999_999_999),
                _ => bounded(
                    parse_fraction_num(s, i, width(Nat::cast_ref(field(f, 0))), 9),
                    0,
                    999_999_999,
                ),
            }
        }
        // A, N: offsets
        26 | 28 => parse_flexible_num_r(s, i, padding()).map(|(j, n)| (j, n.to_int().into_obj())),
        // n
        27 => flex(0, 999_999_999),
        // V: `unk`, or an identifier
        29 => {
            if c.u8(0) == 0 {
                pstring(s, i, "unk").map(|(j, ())| (j, LString::new("unk").into_obj()))
            } else {
                parse_identifier(s, i)
            }
        }
        // z, v
        30 | 31 => parse_identifier(s, i),
        // O: `GMT` and an offset
        32 => {
            let (j, ()) = pstring(s, i, "GMT")?;
            if c.u8(0) == 0 {
                parse_offset(s, j, Reason::Optional, Reason::No, true)
            } else {
                parse_offset(s, j, Reason::Yes, Reason::Optional, true)
            }
        }
        // X: an offset, or `Z`
        33 => {
            let (mins, secs, colon) = match c.u8(0) {
                0 => (Reason::Optional, Reason::No, false),
                1 => (Reason::Yes, Reason::No, false),
                2 => (Reason::Yes, Reason::No, true),
                3 => (Reason::Yes, Reason::Optional, false),
                _ => (Reason::Yes, Reason::Optional, true),
            };
            alt(
                s,
                i,
                |s, i| parse_offset(s, i, mins, secs, colon),
                |s, i| pstring(s, i, "Z").map(|(j, ())| (j, Int::from_i64(0).into_obj())),
            )
        }
        // x
        34 => {
            let (mins, secs, colon) = match c.u8(0) {
                0 => (Reason::Optional, Reason::No, false),
                1 => (Reason::Yes, Reason::No, false),
                2 => (Reason::Yes, Reason::Optional, true),
                3 => (Reason::Yes, Reason::Optional, false),
                _ => (Reason::Yes, Reason::Yes, true),
            };
            parse_offset(s, i, mins, secs, colon)
        }
        // Z
        _ => match c.u8(0) {
            0 => parse_offset(s, i, Reason::Yes, Reason::No, false),
            1 => {
                let (j, ()) = pstring(s, i, "GMT")?;
                let (k, o) = optional(s, j, |s, i| {
                    parse_offset(s, i, Reason::Yes, Reason::No, true)
                })?;
                Ok((k, o.unwrap_or_else(|| Int::from_i64(0).into_obj())))
            }
            _ => alt(
                s,
                i,
                |s, i| pstring(s, i, "Z").map(|(j, ())| (j, Int::from_i64(0).into_obj())),
                |s, i| parse_offset(s, i, Reason::Yes, Reason::Optional, true),
            ),
        },
    }
}

// ----- the Lean entries

type It = Sigma<LString, StringPos>;

/// The iterator's position, which its type proves to be one of its string.
fn offset(it: &It) -> usize {
    string::offset(it.snd().as_obj())
}

/// The input moved to `j`: the same object when it did not move.
fn moved(it: &It, j: usize) -> It {
    if j == offset(it) {
        it.clone()
    } else {
        Sigma::mk(it.fst().clone(), string::position(j))
    }
}

/// A Rust answer as Lean's `ParseResult` on input `it`.
fn result(it: &It, r: R<Obj>) -> ParseResult<Obj, It> {
    match r {
        Ok((j, v)) => ParseResult::success(moved(it, j), v),
        Err((at, e)) => {
            let e = match e {
                PErr::Eof => Error::eof(),
                PErr::Other(m) => Error::other(LString::new(&m)),
            };
            ParseResult::error(moved(it, at), e)
        }
    }
}

/// The first half of Lean's `bind` of a parser that a caller gives, run on `it`: the input that it leaves, and its value; or its
/// answer whole, which is an error. (spec 002 FR36: a parser is any function. What it leaves may be of another text than `it`, so
/// that no place in it means anything for `it`'s.)
fn given(p: &Obj, it: It) -> Result<(It, Obj), ParseResult<Obj, It>> {
    let r = ParseResult::<Obj, It>::from_obj(Closure::cast_ref(p).apply1(it.into_obj()));
    match r.view() {
        ParseResultView::Success { pos, res } => Ok((pos.clone(), res.clone())),
        ParseResultView::Error { .. } => Err(r),
    }
}

/// `parseNum size` (private).
#[lean_obj::lean_export("_private.Std.Time.Format.Basic.0.Std.Time.parseNum", boxed)]
pub fn parse_num(size: &Nat, it: It) -> ParseResult<Nat, It> {
    let r = parse_num_r(it.fst().as_str(), offset(&it), width(size));
    lean_obj::retype(result(&it, r.map(|(j, n)| (j, n.into_obj()))))
}

/// `parseNum`'s digit parser (`satisfy Char.isDigit`, `parseNum._lam_0`).
#[lean_obj::lean_export("_private.Std.Time.Format.Basic.0.Std.Time.parseNum._lam_0")]
pub fn parse_num_digit(it: Obj) -> Obj {
    let it = It::from_obj(it);
    let r = digit(it.fst().as_str(), offset(&it));
    result(&it, r.map(|(j, c)| (j, Obj::boxed(c as usize)))).into_obj()
}

/// `parseFlexibleNum size` (private).
#[lean_obj::lean_export("_private.Std.Time.Format.Basic.0.Std.Time.parseFlexibleNum", boxed)]
pub fn parse_flexible_num(size: &Nat, it: It) -> ParseResult<Nat, It> {
    let r = parse_flexible_num_r(it.fst().as_str(), offset(&it), width(size));
    lean_obj::retype(result(&it, r.map(|(j, n)| (j, n.into_obj()))))
}

/// `parseNatToBounded p` into `lo … hi` (private).
#[lean_obj::lean_export("_private.Std.Time.Format.Basic.0.Std.Time.parseNatToBounded")]
pub fn parse_nat_to_bounded(lo: Nat, hi: Nat, p: Obj, it: It) -> ParseResult<Obj, It> {
    let (rest, n) = match given(&p, it) {
        Ok(answer) => answer,
        Err(e) => return e,
    };
    match bounded_nat(Nat::cast_ref(&n), &lo, &hi) {
        Ok(n) => ParseResult::success(rest, n),
        Err(why) => ParseResult::error(rest, Error::other(LString::new(&why))),
    }
}

/// `parseSigned p` (private).
#[lean_obj::lean_export("_private.Std.Time.Format.Basic.0.Std.Time.parseSigned")]
pub fn parse_signed(p: Obj, it: It) -> ParseResult<Int, It> {
    let (j, minus) = match sign(it.fst().as_str(), offset(&it)) {
        Ok(sign) => sign,
        Err(e) => return lean_obj::retype(result(&it, Err(e))),
    };
    match given(&p, moved(&it, j)) {
        Ok((rest, n)) => ParseResult::success(rest, signed(minus, Nat::cast_ref(&n))),
        Err(e) => lean_obj::retype(e),
    }
}

/// `exactlyChars.go p size acc count` (private): `p` until `size` characters are read.
#[lean_obj::lean_export("_private.Std.Time.Format.Basic.0.Std.Time.exactlyChars.go", boxed)]
pub fn exactly_chars_go(
    p: Obj,
    size: &Nat,
    acc: LString,
    count: Nat,
    it: It,
) -> ParseResult<LString, It> {
    let (mut acc, mut it) = (acc, it);
    // `p` may read nothing, so the count goes on whatever the string's length is
    let one = Nat::small(1);
    let mut left = size.sub(&count);
    while !left.is_zero() {
        let (rest, c) = match given(&p, it) {
            Ok(answer) => answer,
            Err(e) => return lean_obj::retype(e),
        };
        // (spec 010 FR84: `unsafe` code can make a number of it that is no character)
        acc = slean_rt::string::push(acc, c.unbox().expect("a Char") as u32);
        it = rest;
        left = left.sub(&one);
    }
    ParseResult::success(it, acc)
}

/// `parseWith config modifier` (private), run on `it`.
#[lean_obj::lean_export("_private.Std.Time.Format.Basic.0.Std.Time.parseWith")]
pub fn parse_with(config_obj: FormatConfig, modifier: Modifier, it: It) -> ParseResult<Obj, It> {
    let cfg = config(config_obj.as_obj());
    let r = parse_with_r(&cfg, modifier.as_obj(), it.fst().as_str(), offset(&it));
    result(&it, r)
}

/// `builderParser.go format func` (private, for the builder `func`): each modifier parsed and
/// given to `func`, each literal skipped, then `func`'s date and the end of the input.
#[lean_obj::lean_export("_private.Std.Time.Format.Basic.0.Std.Time.GenericFormat.builderParser.go", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn builder_parser_go(
    config_obj: FormatConfig,
    format: List<FormatPart>,
    func: Obj,
    it: It,
) -> ParseResult<Obj, It> {
    let cfg = config(config_obj.as_obj());
    let format = format.into_obj();
    let s = it.fst().as_str();
    let mut i = offset(&it);
    let mut func = func;
    let mut parts = format;
    loop {
        let Some(cell) = parts.ctor() else { break };
        let part = cell.field(0).clone();
        let rest = cell.field(1).clone();
        let pc = part.ctor().expect("a FormatPart");
        if pc.tag() == 0 {
            match pstring(s, i, LString::cast_ref(pc.field(0)).as_str()) {
                Ok((j, ())) => i = j,
                Err(e) => return result(&it, Err(e)),
            }
        } else {
            match parse_with_r(&cfg, pc.field(0), s, i) {
                Ok((j, v)) => {
                    i = j;
                    func = Closure::from_obj(func).into_apply1(v);
                }
                Err(e) => return result(&it, Err(e)),
            }
        }
        parts = rest;
    }
    let r = match func.ctor() {
        None => fail(i, "invalid date."),
        Some(c) if i == s.len() => Ok((i, c.field(0).clone())),
        Some(_) => fail(i, "expected end of input"),
    };
    result(&it, r)
}

/// `GenericFormat.parseBuilder`'s parser (`parseBuilder._redArg._lam_0`): `builderParser.go`.
#[lean_obj::lean_export("Std.Time.GenericFormat.parseBuilder._redArg._lam_0")]
pub fn parse_builder_lam(config_obj: Obj, format: Obj, func: Obj, it: Obj) -> Obj {
    let (c, f) = (FormatConfig::from_obj(config_obj), List::from_obj(format));
    builder_parser_go(c, f, func, It::from_obj(it)).into_obj()
}

/// `Std.Time.GenericFormat.parseBuilder format builder input`: the builder's date, or
/// `offset N: <error>`.
#[lean_obj::lean_export("Std.Time.GenericFormat.parseBuilder", erased = [1], boxed, red_arg(x2, x3, x4))]
pub fn parse_builder(
    _aw: &Awareness,
    format: GenericFormat,
    builder: Obj,
    input: LString,
) -> Except<LString, Obj> {
    let f = format.as_obj();
    let cfg = FormatConfig::from_obj(field(f, 0).clone());
    let string = List::from_obj(field(f, 1).clone());
    let it = Sigma::mk(input, string::position(0));
    let r = builder_parser_go(cfg, string, builder, it);
    match r.view() {
        ParseResultView::Success { res, .. } => Except::ok(res.clone()),
        ParseResultView::Error { pos, err } => {
            let msg = string::error_text(err);
            Except::error(LString::new(&format!("offset {}: {}", offset(pos), msg)))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn int(o: &Obj) -> i64 {
        Int::cast_ref(o).to_i64().unwrap()
    }

    /// spec 002 FR29: offsets parse as Std.Time's `parseOffset` reads them (one or two hour digits,
    /// the colon only where asked, the parts' bounds), with its errors at the position Lean gives.
    #[test]
    fn offsets_parse_as_lean_parses_them() {
        let ok = |s: &str, m, sec, colon| {
            let (j, v) = parse_offset(s, 0, m, sec, colon).unwrap();
            (j, int(&v))
        };
        assert_eq!(
            ok("+05:30", Reason::Yes, Reason::Optional, true),
            (6, 19800)
        );
        assert_eq!(ok("+5:30", Reason::Yes, Reason::Optional, true), (5, 19800));
        assert_eq!(ok("-08", Reason::Optional, Reason::No, false), (3, -28800));
        assert_eq!(ok("+0130", Reason::Yes, Reason::No, false), (5, 5400));
        assert_eq!(
            parse_offset("+24", 0, Reason::Optional, Reason::No, true).unwrap_err(),
            (
                3,
                PErr::Other("invalid hour offset: 24. Must be between 0 and 23.".into())
            )
        );
        assert_eq!(
            parse_offset("x", 0, Reason::Yes, Reason::No, true).unwrap_err(),
            (0, PErr::Other("expected: '-'".into()))
        );
    }

    /// spec 002 FR29: symbols are tried in order, each only after the one before failed without
    /// consuming, and a miss reports the last symbol (`expected: Dec` for a month).
    #[test]
    fn symbols_report_the_last_alternative() {
        let months: Vec<(String, Obj)> = [
            "Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec",
        ]
        .iter()
        .enumerate()
        .map(|(i, m)| (m.to_string(), Obj::boxed(i)))
        .collect();
        let (j, v) = from_symbols("May 5", 0, &months).unwrap();
        assert_eq!((j, v.unbox()), (3, Some(4)));
        assert_eq!(
            from_symbols("Xyz", 0, &months).unwrap_err(),
            (0, PErr::Other("expected: Dec".into()))
        );
    }

    /// spec 002 FR29: numbers: exact widths, at-least widths, fractions padded to nanoseconds, and
    /// the bounded check's message at the position after the number.
    #[test]
    fn numbers_parse_with_lean_widths_and_bounds() {
        let n = |r: R<Nat>| r.map(|(j, v)| (j, v.to_u64().unwrap()));
        assert_eq!(n(parse_num_r("2024-", 0, 4)), Ok((4, 2024)));
        assert_eq!(
            n(parse_num_r("24-", 0, 4)),
            Err((2, PErr::Other("condition not satisfied".into())))
        );
        assert_eq!(n(parse_flexible_num_r("123x", 0, 1)), Ok((3, 123)));
        assert_eq!(n(parse_fraction_num("123", 0, 3, 9)), Ok((3, 123_000_000)));
        assert_eq!(n(parse_num_r("12345678", 0, 9)), Err((8, PErr::Eof)));
        assert_eq!(
            bounded(parse_flexible_num_r("13", 0, 1), 1, 12).map(|(j, v)| (j, int(&v))),
            Err((
                2,
                PErr::Other("need a natural number in the interval of 1 to 12".into())
            ))
        );
        let (j, v) = parse_signed_r("-0044", 0, |s, i| parse_num_r(s, i, 4)).unwrap();
        assert_eq!((j, int(&v)), (5, -44));
    }
}

// ----- `Formats.iso8601.parse` (private `parser` and `DateBuilder.build`)

/// `Formats.iso8601.parse input` (`format`: that format, `uuuu-MM-dd'T'HH:mm:ssXXX`), run: each
/// literal matched, each modifier parsed, the date built ("could not parse the date" when its month
/// has no such day), then the end of the input; an error is `offset <byte>: <message>`.
pub(crate) fn iso8601_parse(format: &Obj, input: &str) -> Result<DateTime, String> {
    let cfg = config(field(format, 0));
    let run = || -> R<DateTime> {
        let mut values = Vec::new();
        let mut i = 0;
        let mut parts = field(format, 1);
        while let Some(cell) = parts.ctor() {
            let part = cell.field(0).ctor().expect("a FormatPart");
            if part.tag() == 0 {
                (i, ()) = pstring(input, i, LString::cast_ref(part.field(0)).as_str())?;
            } else {
                let (j, v) = parse_with_r(&cfg, part.field(0), input, i)?;
                values.push(v);
                i = j;
            }
            parts = cell.field(1);
        }
        let [year, month, day, hour, minute, second, offset] =
            values.try_into().expect("the format's seven modifiers");
        let leap = is_leap(&Exact::of(&year));
        if exact::bounded(&day) > days_in_month(leap, exact::bounded(&month)) {
            return fail(i, "could not parse the date");
        }
        let date = PlainDate::mk(Int::from_obj(year), month, day);
        let time = PlainTime::mk(hour, minute, second, Int::from_i64(0).into_obj());
        // the zone is named after its offset
        let offset = Offset::from_obj(offset);
        let name = super::zoned::offset_to_iso_string(offset.clone(), true);
        let zone = TimeZone::mk(offset, name.clone(), name, false);
        let rules = super::date_time::zone_rules_of_time_zone(&zone);
        let date = super::date_time::of_plain_date_time(PlainDateTime::mk(date, time), rules);
        if i != input.len() {
            return fail(i, "expected end of input");
        }
        Ok((i, date))
    };
    run().map(|(_, d)| d).map_err(|(at, e)| {
        let msg = match e {
            PErr::Eof => "unexpected end of input".to_string(),
            PErr::Other(m) => m,
        };
        format!("offset {at}: {msg}")
    })
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, obj};
    lean_obj::import! {
        pap fn p_l_std_time_awareness_instcoetimezone_lam_0_0() -> lean_obj::closure::Closure = "l_Std_Time_Awareness_instCoeTimeZone___lam__0" / 1;
        pap fn p_l_std_time_instcoemodifierformatpart_lam_0_0() -> lean_obj::closure::Closure = "l_Std_Time_instCoeModifierFormatPart___lam__0" / 1;
        pap fn p_l_std_time_instcoestringformatpart_lam_0_0() -> lean_obj::closure::Closure = "l_Std_Time_instCoeStringFormatPart___lam__0" / 1;
    }
    lean_obj::global! {
        pub static G_L_STD_TIME_DATEFORMAT_ENUS: lean_obj::Obj = "l_Std_Time_DateFormat_enUS";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Std.Time.Format.Basic.0.Std.Time.parseFormatPart._closed_0._boxed_const_1", module = "Std.Time.Format.Basic")] pub c_l_private_std_time_format_basic_0_std_time_parseformatpart_closed_0_boxed_const_1 "_private.Std.Time.Format.Basic.0.Std.Time.parseFormatPart._closed_0._boxed_const_1" = {
        let x_1 = 34u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Std.Time.Format.Basic.0.Std.Time.parseFormatPart._closed_1._boxed_const_1", module = "Std.Time.Format.Basic")] pub c_l_private_std_time_format_basic_0_std_time_parseformatpart_closed_1_boxed_const_1 "_private.Std.Time.Format.Basic.0.Std.Time.parseFormatPart._closed_1._boxed_const_1" = {
        let x_1 = 39u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Std.Time.Format.Basic.0.Std.Time.parseOffset._lam_0._boxed_const_1", module = "Std.Time.Format.Basic")] pub c_l_private_std_time_format_basic_0_std_time_parseoffset_lam_0_boxed_const_1 "_private.Std.Time.Format.Basic.0.Std.Time.parseOffset._lam_0._boxed_const_1" = {
        let x_1 = 58u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Awareness.instCoeTimeZone", module = "Std.Time.Format.Basic")] pub c_l_std_time_awareness_instcoetimezone "Std.Time.Awareness.instCoeTimeZone" = { obj(p_l_std_time_awareness_instcoetimezone_lam_0_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instCoeModifierFormatPart", module = "Std.Time.Format.Basic")] pub c_l_std_time_instcoemodifierformatpart "Std.Time.instCoeModifierFormatPart" = { obj(p_l_std_time_instcoemodifierformatpart_lam_0_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instCoeStringFormatPart", module = "Std.Time.Format.Basic")] pub c_l_std_time_instcoestringformatpart "Std.Time.instCoeStringFormatPart" = { obj(p_l_std_time_instcoestringformatpart_lam_0_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instInhabitedFormatConfig", module = "Std.Time.Format.Basic")] pub c_l_std_time_instinhabitedformatconfig "Std.Time.instInhabitedFormatConfig" = { c_l_std_time_instinhabitedformatconfig_default() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instInhabitedFormatConfig.default", module = "Std.Time.Format.Basic")] pub c_l_std_time_instinhabitedformatconfig_default "Std.Time.instInhabitedFormatConfig.default" = {
        let v7513_x_1 = G_L_STD_TIME_DATEFORMAT_ENUS.get().clone();
        let v7513_x_2 = 0u8;
        ctor(0, [v7513_x_1.clone()], 1).u8(0, v7513_x_2).finish()
    } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "parse/derived.rs"]
pub mod derived;
