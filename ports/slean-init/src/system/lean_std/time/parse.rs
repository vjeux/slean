//! Std.Time's parsers (src/Std/Time/Format/Basic.lean, Lean v4.37.0: `parseWith` and its helpers,
//! the builder's parser, `GenericFormat.parseBuilder` and `GenericFormat.parse`'s date builder),
//! over Std.Internal.Parsec.String's input, a string with a byte position in it, with
//! Std.Internal.Parsec's semantics: an alternative is tried only when the one before it failed
//! without consuming input, and errors carry their position. The locale (its symbols, the first
//! day of the week and the minimal days of the first week) is read from the format's
//! configuration (`FormatConfig.dateformat`). A numeric field of no fixed width reads the digits
//! the numeric fields right after it leave (`reserve`, `reservedDigits` of the rest of the format),
//! so that patterns such as `uMMdd` split a run of digits.

use super::exact::{self, Exact};
use super::format::{days_in_month, is_leap};
use lean_obj::closure::Closure;
use lean_obj::{Int, LArray, LString, Nat, Obj, Value as _};
use lean_types::List;
use lean_types::OptionApi as _;
use lean_types::init::core::{Sigma, SigmaApi as _};
use lean_types::init::data::string::defs::StringPos;
use lean_types::init::prelude::{Except, ExceptApi as _};
use lean_types::lean_std::internal::parsec::basic::{
    Error, ErrorApi as _, ErrorView, ParseResult, ParseResultApi as _, ParseResultView,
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

type LOption<T> = lean_types::Option<T>;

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

/// `satisfy Char.isDigit`.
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

<<<<<<< branch
/// The number a run of digits spells (`String.toNat!`, and `parseNum`'s `10 * acc + digit`).
fn to_nat(digits: &str) -> Nat {
||||||| base
/// `String.toNat!` of a run of digits (`0` for none: the panic's default).
fn to_nat(digits: &str) -> Nat {
=======
/// `String.toNat!` of a run of digits (`0` for none: the panic's default).
pub(super) fn to_nat(digits: &str) -> Nat {
>>>>>>> main
    let mut n = Nat::from_u64(0);
    let ten = Nat::from_u64(10);
    for b in digits.bytes() {
        n = n.mul(&ten).add(&Nat::from_u64(u64::from(b - b'0')));
    }
    n
}

/// `parseNum size`: exactly `size` digits, as a number.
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

/// `digitRunLength`: the number of digits at `i`, none consumed.
fn digit_run_length(s: &str, i: usize) -> usize {
    s.as_bytes()
        .get(i..)
        .map_or(0, |r| r.iter().take_while(|b| b.is_ascii_digit()).count())
}

/// `parseVarWidthNum width reserve`: at least `width` digits, the run of digits but the `reserve`
/// digits the next fields take; with no `reserve` (one of those fields varies in width),
/// `parseFlexibleNum width`.
fn parse_var_width_num(s: &str, i: usize, width: usize, reserve: Option<usize>) -> R<Nat> {
    match reserve {
        None => parse_flexible_num_r(s, i, width),
        Some(r) => parse_num_r(s, i, width.max(digit_run_length(s, i).saturating_sub(r))),
    }
}

/// `parseFourDigitYear negative reserve`: four digits, or as many as `parseVarWidthNum 4 reserve`
/// reads after a sign (`+`, or `-` when `negative`), which `padFourDigitYear` writes before a year
/// of more than four digits.
fn parse_four_digit_year(s: &str, i: usize, negative: bool, reserve: Option<usize>) -> R<Obj> {
    let sign = |s: &str, i: usize| -> R<i64> {
        alt(
            s,
            i,
            |s, i| pchar(s, i, '+').map(|(j, _)| (j, 1)),
            |s, i| {
                if negative {
                    pchar(s, i, '-').map(|(j, _)| (j, -1))
                } else {
                    fail(i, "expected: +")
                }
            },
        )
    };
    let (j, sign) = optional(s, i, sign)?;
    let (k, digits) = match sign {
        Some(_) => parse_var_width_num(s, j, 4, reserve)?,
        None => parse_num_r(s, j, 4)?,
    };
    let v = digits.to_int();
    Ok((k, if sign == Some(-1) { v.neg() } else { v }.into_obj()))
}

/// `parseFractionNum size pad`.
fn parse_fraction_num(s: &str, i: usize, size: usize, pad: usize) -> R<Nat> {
    let (j, mut d) = exactly_chars(s, i, size, digit)?;
    let len = d.chars().count();
    d.extend(std::iter::repeat_n('0', pad.saturating_sub(len)));
    Ok((j, to_nat(&d)))
}

/// `parseNatToBounded p` into `lo … hi`.
fn bounded_nat(r: R<Nat>, lo: &Nat, hi: &Nat) -> R<Obj> {
    let (j, n) = r?;
    if *lo <= n && n <= *hi {
        return Ok((j, n.to_int().into_obj()));
    }
    fail(
        j,
        format!("need a natural number in the interval of {lo} to {hi}"),
    )
}

/// [`bounded_nat`] between the bounds of a date's part.
fn bounded(r: R<Nat>, lo: usize, hi: usize) -> R<Obj> {
    bounded_nat(r, &Nat::small(lo), &Nat::small(hi))
}

/// `parseSigned p`.
fn parse_signed_r(s: &str, i: usize, p: impl Fn(&str, usize) -> R<Nat>) -> R<Obj> {
    let (j, sign) = optional(s, i, |s, i| pstring(s, i, "-"))?;
    let (k, n) = p(s, j)?;
    let v = n.to_int();
    Ok((k, if sign.is_some() { v.neg() } else { v }.into_obj()))
}

/// `parseIdentifier`: letters, digits, `_`, `-`, `+`, `/` and `:` (`Char.isAlpha` and
/// `Char.isDigit` are ASCII's).
fn parse_identifier(s: &str, i: usize) -> R<Obj> {
    let ok = |c: char| c.is_ascii_alphanumeric() || matches!(c, '_' | '-' | '+' | '/' | ':');
    let (j, first) = satisfy(s, i, ok)?;
    let (k, rest) = many_chars(s, j, |s, i| satisfy(s, i, ok))?;
    let mut id = String::from(first);
    id.push_str(&rest);
    Ok((k, LString::new(&id).into_obj()))
}

/// `TimeZone.GMT.name`.
const GMT_NAME: &str = "Greenwich Mean Time";

/// `parseZoneId`: `TimeZone.GMT`'s name, which has spaces, whole, or else an identifier.
fn parse_zone_id(s: &str, i: usize) -> R<Obj> {
    alt(
        s,
        i,
        |s, i| pstring(s, i, GMT_NAME).map(|(j, ())| (j, LString::new(GMT_NAME).into_obj())),
        parse_identifier,
    )
}

/// `parseName names`: the first of `names` the input starts with, tried in order, as its index
/// (`parseFromSymbols`: a miss reports the last name).
fn parse_name(s: &str, i: usize, names: &[String]) -> R<usize> {
    let mut r: R<usize> = fail(i, "no match");
    for (k, name) in names.iter().enumerate() {
        r = match r {
            Err((at, _)) if at == i => pstring(s, i, name).map(|(j, ())| (j, k)),
            r => r,
        };
    }
    r
}

/// `Reason` (`parseOffset`'s): required, absent or optional.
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

/// `Offset.zero`.
fn zero() -> Obj {
    Int::from_i64(0).into_obj()
}

/// `parseOffsetX format` (`OffsetX`: hour, hourMinute, hourMinuteColon, hourMinuteSecond,
/// hourMinuteSecondColon): the `x` forms, which `X` reads too.
fn parse_offset_x(s: &str, i: usize, format: u8) -> R<Obj> {
    let (minutes, seconds, colon) = match format {
        0 => (Reason::Optional, Reason::No, false),
        1 => (Reason::Yes, Reason::No, false),
        2 => (Reason::Yes, Reason::Optional, true),
        3 => (Reason::Yes, Reason::Optional, false),
        _ => (Reason::Yes, Reason::Optional, true),
    };
    parse_offset(s, i, minutes, seconds, colon)
}

/// `parseGmtOffset minutes`: `GMT`, then optionally an offset whose minutes are `minutes`.
fn parse_gmt_offset(s: &str, i: usize, minutes: Reason) -> R<Obj> {
    let (j, ()) = pstring(s, i, "GMT")?;
    let (k, offset) = optional(s, j, |s, i| {
        parse_offset(s, i, minutes, Reason::Optional, true)
    })?;
    Ok((k, offset.unwrap_or_else(zero)))
}

// ----- the configuration and the modifier, read from their Lean objects

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a structure").field(i)
}

/// A structure's byte scalar at `offset` of its scalar area.
fn scalar_u8(o: &Obj, offset: usize) -> u8 {
    o.ctor().expect("a structure").u8(offset)
}

/// `Text`: short, full, narrow, two letters (an enumeration).
const SHORT: u8 = 0;
const FULL: u8 = 1;
const NARROW: u8 = 2;

/// A locale's symbols (`DateFormatSymbols`), read from the configuration, and the name tables of
/// each `Text` presentation (`monthNames` … `extendedDayPeriodNames`).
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

    /// `monthNames text`.
    fn months(&self, text: u8) -> Vec<String> {
        self.strings(match text {
            FULL => 0,
            NARROW => 2,
            _ => 1,
        })
    }

    /// `weekdayNames text`, from Monday.
    fn weekdays(&self, text: u8) -> Vec<String> {
        self.strings(match text {
            SHORT => 4,
            FULL => 3,
            NARROW => 5,
            _ => 6,
        })
    }

    /// `eraNames text`: BCE, then CE.
    fn eras(&self, text: u8) -> Vec<String> {
        self.strings(match text {
            FULL => 8,
            NARROW => 9,
            _ => 7,
        })
    }

    /// `quarterNames text`.
    fn quarters(&self, text: u8) -> Vec<String> {
        self.strings(match text {
            SHORT => 10,
            FULL => 11,
            _ => 12,
        })
    }

    /// `markerNames text`: AM, then PM.
    fn markers(&self, text: u8) -> Vec<String> {
        let (am, pm) = match text {
            FULL => (15, 16),
            NARROW => (17, 18),
            _ => (13, 14),
        };
        vec![self.string(am), self.string(pm)]
    }

    /// `dayPeriodNames text`: midnight, noon, AM and PM, in the order that parsing tries them
    /// (`DayPeriodSymbols` holds am, pm, noon, midnight).
    fn day_periods(&self, text: u8) -> Vec<String> {
        let d = field(
            self.0,
            match text {
                FULL => 20,
                NARROW => 21,
                _ => 19,
            },
        );
        let name = |k: usize| LString::cast_ref(field(d, k)).as_str().to_string();
        vec![name(3), name(2), name(0), name(1)]
    }

    /// `extendedDayPeriodNames text`.
    fn extended_day_periods(&self, text: u8) -> Vec<String> {
        self.strings(match text {
            FULL => 23,
            NARROW => 24,
            _ => 22,
        })
    }
}

/// `FormatConfig`: whether leap seconds parse, and its `DateFormat`: the first day of the week (a
/// `Weekday` tag, Monday 0), the minimal days of the first week, the symbols.
struct Config<'a> {
    allow_leap_seconds: bool,
    first_day_of_week: u8,
    min_days: i64,
    symbols: Symbols<'a>,
}

impl Config<'_> {
    /// The first day of the week's ordinal (Monday 1 … Sunday 7).
    fn first_day(&self) -> i64 {
        i64::from(self.first_day_of_week) + 1
    }
}

fn config(c: &Obj) -> Config<'_> {
    let dateformat = field(c, 0);
    Config {
        allow_leap_seconds: scalar_u8(c, 0) != 0,
        first_day_of_week: scalar_u8(dateformat, 0),
        min_days: Int::cast_ref(field(dateformat, 0)).to_i64().unwrap_or(0),
        symbols: Symbols(field(dateformat, 1)),
    }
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

// `Modifier`'s constructors by tag: G 0, u 1, y 2, D 3, M 4, L 5, d 6, Q 7, q 8, Y 9, w 10, W 11,
// E 12, e 13, c 14, F 15, a 16, b 17, B 18, h 19, K 20, k 21, H 22, m 23, s 24, S 25, A 26, n 27,
// N 28, V 29, z 30, v 31, O 32, X 33, x 34, Z 35.

/// `isNumericModifier m`: whether the field is written as digits.
fn is_numeric(m: &Obj) -> bool {
    let c = m.ctor().expect("a Modifier");
    match c.tag() {
        1..=3 | 6 | 9..=11 | 15 | 19..=28 => true,
        4 | 5 | 7 | 8 | 13 | 14 => number_or_text(c.field(0)).is_ok(),
        _ => false,
    }
}

/// `fixedDigits m`: the digits a numeric field always takes, its letter count once that covers
/// the field's largest value (`covering`); `None` for a field that can take more.
fn fixed_digits(m: &Obj) -> Option<usize> {
    let c = m.ctor().expect("a Modifier");
    let covering = |digits: usize, p: usize| (p >= digits).then_some(p);
    let number = || nat(c.field(0));
    let inl = || number_or_text(c.field(0)).ok();
    match c.tag() {
        1 | 2 | 9 => match year_fmt(c.field(0)) {
            YearFmt::Two => Some(2),
            YearFmt::Four => Some(4),
            _ => None,
        },
        // S: `nano`, or `truncated n`
        25 => match c.field(0).unbox() {
            Some(0) => Some(9),
            _ => Some(nat(field(c.field(0), 0))),
        },
        7 | 8 | 13 | 14 => inl().and_then(|p| covering(1, p)),
        11 | 15 => covering(1, number()),
        6 | 10 | 19..=24 => covering(2, number()),
        4 | 5 => inl().and_then(|p| covering(2, p)),
        3 => covering(3, number()),
        26 => covering(8, number()),
        27 => covering(9, number()),
        28 => covering(14, number()),
        _ => None,
    }
}

/// `reservedDigits rest` (`rest` a `FormatString`): the digits the numeric fields at its start
/// take; `Some(0)` when it starts with no numeric field, `None` when one of them has no fixed
/// width.
fn reserved_digits(rest: &Obj) -> Option<usize> {
    let mut total: usize = 0;
    let mut parts = rest;
    while let Some(cell) = parts.ctor() {
        let part = cell.field(0).ctor().expect("a FormatPart");
        if part.tag() == 0 || !is_numeric(part.field(0)) {
            break;
        }
        total = total.saturating_add(fixed_digits(part.field(0))?);
        parts = cell.field(1);
    }
    Some(total)
}

/// `parseField m width reserve`: exactly the field's fixed digits, else `parseVarWidthNum width
/// reserve`.
fn parse_field(s: &str, i: usize, m: &Obj, width: usize, reserve: Option<usize>) -> R<Nat> {
    match fixed_digits(m) {
        Some(fixed) => parse_num_r(s, i, fixed),
        None => parse_var_width_num(s, i, width, reserve),
    }
}

/// A year's parser: `y` unsigned (`parseFourDigitYear false`), `u` and `Y` signed.
fn parse_year(s: &str, i: usize, fmt: &YearFmt, signed: bool, reserve: Option<usize>) -> R<Obj> {
    let int = |r: R<Nat>| r.map(|(j, v)| (j, v.to_int().into_obj()));
    match fmt {
        YearFmt::Two => {
            let (j, n) = parse_num_r(s, i, 2)?;
            Ok((j, Int::from_i64(2000).add(&n.to_int()).into_obj()))
        }
        YearFmt::Four => parse_four_digit_year(s, i, signed, reserve),
        YearFmt::Any if signed => {
            parse_signed_r(s, i, |s, i| parse_var_width_num(s, i, 1, reserve))
        }
        YearFmt::Any => int(parse_var_width_num(s, i, 1, reserve)),
        YearFmt::Extended(n) if signed => {
            parse_signed_r(s, i, |s, i| parse_var_width_num(s, i, *n, reserve))
        }
        YearFmt::Extended(n) => int(parse_var_width_num(s, i, *n, reserve)),
    }
}

/// `parseWith config reserve modifier`, run at `i`: the modifier's value (`TypeFormat modifier`).
fn parse_with_r(cfg: &Config, reserve: Option<usize>, m: &Obj, s: &str, i: usize) -> R<Obj> {
    let c = m.ctor().expect("a Modifier");
    let text = || c.u8(0);
<<<<<<< branch
    let number = |lo: u64, hi: u64| bounded(parse_field(s, i, m, nat(c.field(0)), reserve), lo, hi);
||||||| base
    let padding = || nat(c.field(0));
    let flex = |lo: u64, hi: u64| bounded(parse_flexible_num_r(s, i, padding()), lo, hi);
=======
    let padding = || width(Nat::cast_ref(c.field(0)));
    let flex = |lo: usize, hi: usize| bounded(parse_flexible_num_r(s, i, padding()), lo, hi);
>>>>>>> main
    let sy = &cfg.symbols;
    let name = |names: Vec<String>| parse_name(s, i, &names);
    // an enumeration's index as its tag (`weekdayOfIndex` from Monday, `markerOfIndex`,
    // `extendedDayPeriodOfIndex`), and an ordinal's (`monthOfIndex`, `quarterOfIndex`)
    let tag = |r: R<usize>| r.map(|(j, k)| (j, Obj::boxed(k)));
    let ordinal = |r: R<usize>| r.map(|(j, k)| (j, Int::from_i64(k as i64 + 1).into_obj()));
    match c.tag() {
        // G: `eraOfIndex` (0 BCE, else CE)
        0 => name(sy.eras(text())).map(|(j, k)| (j, Obj::boxed(usize::from(k != 0)))),
        // u, y, Y
        1 | 9 => parse_year(s, i, &year_fmt(c.field(0)), true, reserve),
        2 => parse_year(s, i, &year_fmt(c.field(0)), false, reserve),
        // D: `Sigma.mk true` of a day of a leap year
        3 => {
            let (j, d) = number(1, 366)?;
            let sigma = Obj::new_ctor(0, [Obj::boxed(1), d], 0).finish();
            Ok((j, sigma))
        }
        // M, L
        4 | 5 => match number_or_text(c.field(0)) {
            Ok(p) => bounded(parse_field(s, i, m, p, reserve), 1, 12),
            Err(t) => ordinal(name(sy.months(t))),
        },
        // d
        6 => number(1, 31),
        // Q, q
        7 | 8 => match number_or_text(c.field(0)) {
            Ok(p) => bounded(parse_field(s, i, m, p, reserve), 1, 4),
            Err(t) => ordinal(name(sy.quarters(t))),
        },
        // w, W
        10 => number(1, 53),
        11 => number(1, 6),
        // E
        12 => tag(name(sy.weekdays(text()))),
        // e, c
        13 | 14 => match number_or_text(c.field(0)) {
            Ok(p) => {
<<<<<<< branch
                let (j, n) = parse_field(s, i, m, p, reserve)?;
                let n = n.to_u64().map_or(0, |n| n as i64);
                if !(1..=7).contains(&n) {
                    return fail(j, "need a natural number in the interval of 1 to 7");
                }
                let abs = (n - 1 + cfg.first_day() - 1).rem_euclid(7) + 1;
                // `Bounded.LE.ofNatWrapping abs` into 1 … 7, then the weekday of that ordinal
                Ok((j, Obj::boxed(((abs - 1).rem_euclid(7)) as usize)))
||||||| base
                let (j, n) = parse_flexible_num_r(s, i, p)?;
                let n = n.to_u64().unwrap_or(0) as i64;
                if !(1..=7).contains(&n) {
                    return fail(j, "need a natural number in the interval of 1 to 7");
                }
                let first = i64::from(cfg.first_day_of_week) + 1;
                let abs = (n - 1 + first - 1).rem_euclid(7) + 1;
                // `Bounded.LE.ofNatWrapping abs` into 1 … 7, then the weekday of that ordinal
                Ok((j, Obj::boxed(((abs - 1).rem_euclid(7)) as usize)))
=======
                // (the same bounds and message as `parseNatToBounded`'s)
                let (j, n) = bounded(parse_flexible_num_r(s, i, p), 1, 7)?;
                // the `n`-th day of a week from `first_day_of_week`, both counted from Monday's 0
                let day = exact::bounded(&n) - 1 + i64::from(cfg.first_day_of_week);
                Ok((j, Obj::boxed(day.rem_euclid(7) as usize)))
>>>>>>> main
            }
            Err(t) => tag(name(sy.weekdays(t))),
        },
        // F
        15 => number(1, 5),
        // a: AM 0, PM 1
        16 => tag(name(sy.markers(text()))),
        // b: `dayPeriodOfIndex` (midnight, noon, AM, PM as `DayPeriod`'s tags 3, 2, 0, 1)
        17 => name(sy.day_periods(text())).map(|(j, k)| (j, Obj::boxed([3, 2, 0, 1][k]))),
        // B
        18 => tag(name(sy.extended_day_periods(text()))),
        // h, K, k, H, m
        19 => number(1, 12),
        20 => number(0, 11),
        21 => number(1, 24),
        22 => number(0, 23),
        23 => number(0, 59),
        // s: 0 … 60 with leap seconds, else 0 … 59
        24 => number(0, if cfg.allow_leap_seconds { 60 } else { 59 }),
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
        26 | 28 => {
            parse_field(s, i, m, nat(c.field(0)), reserve).map(|(j, n)| (j, n.to_int().into_obj()))
        }
        // n
        27 => number(0, 999_999_999),
        // V: `unk`, or a zone id
        29 => {
            if c.u8(0) == 0 {
                pstring(s, i, "unk").map(|(j, ())| (j, LString::new("unk").into_obj()))
            } else {
                parse_zone_id(s, i)
            }
        }
        // z, v
        30 | 31 => parse_zone_id(s, i),
        // O: `GMT` and an optional offset, its minutes optional in the short form
        32 => parse_gmt_offset(
            s,
            i,
            if c.u8(0) == 0 {
                Reason::Optional
            } else {
                Reason::Yes
            },
        ),
        // X: an offset, or `Z`
        33 => alt(
            s,
            i,
            |s, i| parse_offset_x(s, i, c.u8(0)),
            |s, i| pstring(s, i, "Z").map(|(j, ())| (j, zero())),
        ),
        // x
        34 => parse_offset_x(s, i, c.u8(0)),
        // Z: hourMinute, full, hourMinuteSecondColon
        _ => match c.u8(0) {
            0 => parse_offset(s, i, Reason::Yes, Reason::Optional, false),
            1 => parse_gmt_offset(s, i, Reason::Yes),
            _ => alt(
                s,
                i,
                |s, i| pstring(s, i, "Z").map(|(j, ())| (j, zero())),
                |s, i| parse_offset(s, i, Reason::Yes, Reason::Optional, true),
            ),
        },
    }
}

// ----- the Lean entries

type It = Sigma<LString, StringPos>;

fn position(n: usize) -> StringPos {
    StringPos::from_obj(Nat::from_u64(n as u64).into_obj())
}

/// The iterator's position, which its type proves to be one of its string.
fn offset(it: &It) -> usize {
    let n = Nat::cast_ref(it.snd().as_obj()).to_u64();
    n.expect("a position of the string") as usize
}

/// The input moved to `j`: the same object when it did not move.
fn moved(it: &It, j: usize) -> It {
    if j == offset(it) {
        it.clone()
    } else {
        Sigma::mk(it.fst().clone(), position(j))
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

/// A Lean parser's answer, run on `it`, as a Rust one.
fn run_lean(p: &Obj, it: &It) -> R<Obj> {
    let r = ParseResult::<Obj, It>::from_obj(Closure::cast_ref(p).apply1(it.clone().into_obj()));
    match r.view() {
        ParseResultView::Success { pos, res } => Ok((offset(pos), res.clone())),
        ParseResultView::Error { pos, err } => Err((
            offset(pos),
            match err.view() {
                ErrorView::Eof => PErr::Eof,
                ErrorView::Other { s } => PErr::Other(s.as_str().to_string()),
            },
        )),
    }
}

/// `parseNum size` (private).
<<<<<<< branch
#[lean_obj::lean_export("_private.Std.Time.Format.Basic.0.Std.Time.parseNum")]
pub fn parse_num(size: Nat, it: It) -> ParseResult<Nat, It> {
    let r = parse_num_r(it.fst().as_str(), offset(&it), nat(size.as_obj()));
||||||| base
#[lean_obj::lean_export("_private.Std.Time.Format.Basic.0.Std.Time.parseNum", boxed)]
pub fn parse_num(size: &Nat, it: It) -> ParseResult<Nat, It> {
    let r = parse_num_r(it.fst().as_str(), offset(&it), nat(size.as_obj()));
=======
#[lean_obj::lean_export("_private.Std.Time.Format.Basic.0.Std.Time.parseNum", boxed)]
pub fn parse_num(size: &Nat, it: It) -> ParseResult<Nat, It> {
    let r = parse_num_r(it.fst().as_str(), offset(&it), width(size));
>>>>>>> main
    lean_obj::retype(result(&it, r.map(|(j, n)| (j, n.into_obj()))))
}

/// `parseFlexibleNum size` (private).
<<<<<<< branch
#[lean_obj::lean_export("_private.Std.Time.Format.Basic.0.Std.Time.parseFlexibleNum")]
pub fn parse_flexible_num(size: Nat, it: It) -> ParseResult<Nat, It> {
    let r = parse_flexible_num_r(it.fst().as_str(), offset(&it), nat(size.as_obj()));
||||||| base
#[lean_obj::lean_export("_private.Std.Time.Format.Basic.0.Std.Time.parseFlexibleNum", boxed)]
pub fn parse_flexible_num(size: &Nat, it: It) -> ParseResult<Nat, It> {
    let r = parse_flexible_num_r(it.fst().as_str(), offset(&it), nat(size.as_obj()));
=======
#[lean_obj::lean_export("_private.Std.Time.Format.Basic.0.Std.Time.parseFlexibleNum", boxed)]
pub fn parse_flexible_num(size: &Nat, it: It) -> ParseResult<Nat, It> {
    let r = parse_flexible_num_r(it.fst().as_str(), offset(&it), width(size));
>>>>>>> main
    lean_obj::retype(result(&it, r.map(|(j, n)| (j, n.into_obj()))))
}

/// `parseNatToBounded p` into `lo … hi` (private).
#[lean_obj::lean_export("_private.Std.Time.Format.Basic.0.Std.Time.parseNatToBounded")]
pub fn parse_nat_to_bounded(lo: Nat, hi: Nat, p: Obj, it: It) -> ParseResult<Obj, It> {
    let r = run_lean(&p, &it).map(|(j, v)| (j, Nat::from_obj(v)));
    result(&it, bounded_nat(r, &lo, &hi))
}

/// `parseSigned p` (private).
#[lean_obj::lean_export("_private.Std.Time.Format.Basic.0.Std.Time.parseSigned")]
pub fn parse_signed(p: Obj, it: It) -> ParseResult<Int, It> {
    let s = it.fst().as_str();
    let r = parse_signed_r(s, offset(&it), |_, i| {
        run_lean(&p, &moved(&it, i)).map(|(j, v)| (j, Nat::from_obj(v)))
    });
    lean_obj::retype(result(&it, r))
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
    let mut acc = acc.as_str().to_string();
    let mut i = offset(&it);
    // `p` may read nothing, so the count goes on whatever the string's length is
    let one = Nat::small(1);
    let mut left = size.sub(&count);
    while !left.is_zero() {
        match run_lean(&p, &moved(&it, i)) {
            Ok((j, c)) => {
                let c = c.unbox().and_then(|c| u32::try_from(c).ok());
                acc.push(c.and_then(char::from_u32).expect("a Char"));
                i = j;
            }
            Err(e) => return lean_obj::retype(result(&it, Err(e))),
        }
        left = left.sub(&one);
    }
    lean_obj::retype(result(&it, Ok((i, LString::new(&acc).into_obj()))))
}

/// `reserve` as a Rust option (a digit count past `usize` reserves every digit).
fn reserve_of(reserve: &LOption<Nat>) -> Option<usize> {
    reserve.get().map(|n| nat(n.as_obj()))
}

/// `parseWith config reserve modifier` (private), run on `it`.
#[lean_obj::lean_export("_private.Std.Time.Format.Basic.0.Std.Time.parseWith")]
pub fn parse_with(
    config_obj: FormatConfig,
    reserve: LOption<Nat>,
    modifier: Modifier,
    it: It,
) -> ParseResult<Obj, It> {
    let cfg = config(config_obj.as_obj());
    let r = parse_with_r(
        &cfg,
        reserve_of(&reserve),
        modifier.as_obj(),
        it.fst().as_str(),
        offset(&it),
    );
    result(&it, r)
}

/// `builderParser.go format func` (private, for the builder `func`): each modifier parsed with
/// the digits the rest of the format reserves and given to `func`, each literal skipped, then
/// `func`'s date and the end of the input.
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
            match parse_with_r(&cfg, reserved_digits(&rest), pc.field(0), s, i) {
                Ok((j, v)) => {
                    i = j;
                    func = Closure::cast_ref(&func).apply1(v);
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
    let it = Sigma::mk(input, position(0));
    let r = builder_parser_go(cfg, string, builder, it);
    match r.view() {
        ParseResultView::Success { res, .. } => Except::ok(res.clone()),
        ParseResultView::Error { pos, err } => {
            let msg = super::super::internal::parsec::string::error_text(err);
            Except::error(LString::new(&format!("offset {}: {}", offset(pos), msg)))
        }
    }
}

<<<<<<< branch
// ----- `GenericFormat.parse` (private `parser`, `DateBuilder.insert` and `DateBuilder.build`)

use super::date_time::{int_obj, int_of};
use lean_types::lean_std::time::date_time::DateTime;
use lean_types::lean_std::time::zoned::time_zone::{TimeZone, TimeZoneApi as _};

/// The values a format's modifiers parsed (`DateBuilder`): each modifier's last value by its
/// constructor's tag, the short zone names (`z` and `v`) apart as the abbreviation.
struct DateBuilder {
    slots: Vec<Option<Obj>>,
    zabbrev: Option<Obj>,
}

impl DateBuilder {
    fn new() -> DateBuilder {
        DateBuilder {
            slots: vec![None; 36],
            zabbrev: None,
        }
    }

    /// `DateBuilder.insert date modifier data`.
    fn insert(&mut self, modifier: &Obj, data: Obj) {
        let c = modifier.ctor().expect("a Modifier");
        // `z` (tag 30) and `v` (31) of `ZoneName.short` (0) are the abbreviation
        if matches!(c.tag(), 30 | 31) && c.u8(0) == 0 {
            self.zabbrev = Some(data);
        } else {
            self.slots[usize::from(c.tag())] = Some(data);
        }
    }

    fn get(&self, tag: usize) -> Option<&Obj> {
        self.slots[tag].as_ref()
    }

    fn int(&self, tag: usize) -> Option<i128> {
        self.get(tag).map(int_of)
    }

    /// `DateBuilder.build builder aw dateformat` (`aw`: `.only tz` when given, else `.any`): the
    /// zone from the offset modifiers, else from an offset-only zone id; the date from the
    /// calendar year (`u`, else `y` by its era) with the month and day, else the day of the year,
    /// else the week fields of the week-based year `Y`, which also places a month and day when
    /// there is no calendar year; the hour from a 12-hour clock and its marker, `H` or `k`; the
    /// time from `N` or `A` when given. `None` when the fields name no date.
    fn build(&self, aw: Option<&TimeZone>, cfg: &Config) -> Option<DateTime> {
        use super::date_time::{of_plain_date_time, plain_time_of_nanos};
        use lean_types::lean_std::time::date::plain_date::{PlainDate, PlainDateApi as _};
        use lean_types::lean_std::time::date_time::plain_date_time::{
            PlainDateTime, PlainDateTimeApi as _,
        };
        use lean_types::lean_std::time::time::plain_time::{PlainTime, PlainTimeApi as _};
        use lean_types::lean_std::time::zoned::time_zone::Offset;
        // O, X, x, Z, else the offset of the first of V, v, z and the abbreviation
        let offset = [32, 33, 34, 35]
            .iter()
            .find_map(|&t| self.int(t))
            .or_else(|| {
                [29, 31, 30]
                    .iter()
                    .find_map(|&t| self.get(t))
                    .or(self.zabbrev.as_ref())
                    .and_then(|id| offset_of_zone_id(LString::cast_ref(id).as_str()))
            })
            .unwrap_or(0);
        let iso = || super::zoned::offset_to_iso_string(Offset::from_obj(int_obj(offset)), true);
        // V, v, z
        let name = [29, 31, 30]
            .iter()
            .find_map(|&t| self.get(t))
            .map_or_else(iso, |s| LString::cast_ref(s).clone());
        let abbreviation = self
            .zabbrev
            .as_ref()
            .map_or_else(iso, |s| LString::cast_ref(s).clone());
        let tz = TimeZone::mk(Offset::from_obj(int_obj(offset)), name, abbreviation, false);
        // u, else y by its era (G, `bce` 0: `convertYearAndEra`'s `1 - y`)
        let ce = self.get(0).is_none_or(|e| e.unbox() != Some(0));
        let calendar_year = self
            .int(1)
            .or_else(|| self.int(2).map(|y| if ce { y } else { 1 - y }));
        // Y
        let based_year = self.int(9);
        // M, L; d
        let month = self.int(4).or_else(|| self.int(5));
        let day = self.int(6);
        let date = if month.is_some() || day.is_some() {
            let (m, d) = (month.unwrap_or(1), day.unwrap_or(1));
            match (calendar_year, based_year) {
                (None, Some(y)) => of_week_year_month_day(cfg, y, m, d),
                (y, _) => of_year_month_day(y.unwrap_or(0), m, d),
            }
        } else if let Some(sigma) = self.get(3) {
            // D: the ordinal `Sigma.mk _ ordinal`
            of_year_ordinal(calendar_year.unwrap_or(0), int_of(field(sigma, 1)))
        } else {
            match (calendar_year, based_year) {
                (None, Some(y)) => {
                    // e, c, E, else the first day of the week, as an ordinal
                    let weekday = [13, 14, 12]
                        .iter()
                        .find_map(|&t| self.get(t))
                        .map_or(cfg.first_day(), |w| w.unbox().unwrap_or(0) as i64 + 1);
                    of_week_date(cfg, y, self.int(10).unwrap_or(1), weekday)
                }
                (y, _) => of_year_month_day(y.unwrap_or(0), 1, 1),
            }
        };
        // the hour of the half day: h mod 12, else K
        let half_day_hour = self
            .int(19)
            .map(|h| h.rem_euclid(12))
            .or_else(|| self.int(20));
        // a, then b (`markerOfDayPeriod`: am, pm, noon, midnight), then B
        // (`markerOfExtendedDayPeriod`: midnight, night, morning, noon, …, the night by the
        // hour): 0 for am, 1 for pm
        let marker = self
            .get(16)
            .map(|a| a.unbox().unwrap_or(0))
            .or_else(|| {
                self.get(17)
                    .map(|b| usize::from(matches!(b.unbox(), Some(1 | 2))))
            })
            .or_else(|| {
                self.get(18).map(|b| match b.unbox() {
                    Some(0 | 2) => 0,
                    Some(1) => usize::from(half_day_hour.unwrap_or(0) >= 6),
                    _ => 1,
                })
            });
        // `HourMarker.toAbsolute` of h, else K on the marker's half of the day
        let of_half_day = |m: usize| {
            self.int(19)
                .map(|h| match (m, h) {
                    (0, 12) => 0,
                    (0, h) => h,
                    (_, 12) => 12,
                    (_, h) => (h + 12).rem_euclid(24),
                })
                .or_else(|| self.int(20).map(|k| if m == 0 { k } else { k + 12 }))
        };
        // H, else k mod 24
        let of_day = self
            .int(22)
            .or_else(|| self.int(21).map(|k| k.rem_euclid(24)));
        // without a marker, h and K are AM hours
        let hour = marker
            .and_then(of_half_day)
            .or(of_day)
            .or_else(|| of_half_day(0))
            .unwrap_or(0);
        let minute = self.int(23).unwrap_or(0);
        let second = self.int(24).unwrap_or(0);
        let nano = self.int(27).or_else(|| self.int(25)).unwrap_or(0);
        let time = match (self.int(28), self.int(26)) {
            (Some(n), _) => plain_time_of_nanos(n),
            (None, Some(ms)) => plain_time_of_nanos(ms * 1_000_000),
            (None, None) => PlainTime::mk(
                int_obj(hour),
                int_obj(minute),
                int_obj(second),
                int_obj(nano),
            ),
        };
        let (y, m, d) = date?;
        let date = PlainDate::mk(Int::cast_ref(&int_obj(y)).clone(), int_obj(m), int_obj(d));
        let zone = aw.cloned().unwrap_or(tz);
        let rules = super::date_time::zone_rules_of_time_zone(&zone);
        Some(of_plain_date_time(PlainDateTime::mk(date, time), rules))
    }
}

/// `offsetOfZoneId? id`: the offset of a `±hh:mm[:ss]` or `GMT±hh:mm[:ss]` zone id, the name of
/// an offset-only zone.
fn offset_of_zone_id(id: &str) -> Option<i128> {
    let (i, _) = optional(id, 0, |s, i| pstring(s, i, "GMT")).ok()?;
    let (j, offset) = parse_offset(id, i, Reason::Yes, Reason::Optional, true).ok()?;
    (j == id.len()).then(|| int_of(&offset))
}

/// `PlainDate.ofYearMonthDay? year month day`: the date, when `day` fits the month.
fn of_year_month_day(y: i128, m: i128, d: i128) -> Option<(i128, i128, i128)> {
    use super::date_time::{is_leap, month_days};
    (d <= month_days(is_leap(y), m)).then_some((y, m, d))
}

/// `PlainDate.ofYearOrdinal year <$> Bounded.ofInt? ordinal`: day `ordinal` of `year`, when the
/// year has it.
fn of_year_ordinal(y: i128, ordinal: i128) -> Option<(i128, i128, i128)> {
    use super::date_time::{is_leap, month_days};
    let leap = is_leap(y);
    if !(1..=365 + i128::from(leap)).contains(&ordinal) {
        return None;
    }
    let mut rest = ordinal;
    (1..=12).find_map(|m| {
        let days = month_days(leap, m);
        if rest <= days {
            Some((y, m, rest))
        } else {
            rest -= days;
            None
        }
    })
}

/// `PlainDate.weekYear` of a date, for the configuration's week (years as the formatter takes
/// them, `i64`).
fn week_year_of(cfg: &Config, (y, m, d): (i128, i128, i128)) -> i128 {
    super::format::week_year(y as i64, m as i64, d as i64, cfg.first_day(), cfg.min_days).into()
}

/// `ofWeekDate dateformat year week weekday` (`weekday` an ordinal): the day `weekday` of week
/// `week` of the week-based year `year`, when that week belongs to the year.
fn of_week_date(cfg: &Config, year: i128, week: i128, weekday: i64) -> Option<(i128, i128, i128)> {
    let start = super::format::start_of_week_based_year(year as i64, cfg.first_day(), cfg.min_days);
    let day_of_week = (weekday - cfg.first_day()).rem_euclid(7);
    let date =
        super::calendar::civil_from_days((start + (week as i64 - 1) * 7 + day_of_week).into());
    (week_year_of(cfg, date) == year).then_some(date)
}

/// `ofWeekYearMonthDay dateformat year month day`: `month` and `day` in `year`, the year before or
/// the year after, the first whose week-based year is `year`.
fn of_week_year_month_day(
    cfg: &Config,
    year: i128,
    m: i128,
    d: i128,
) -> Option<(i128, i128, i128)> {
    [year, year - 1, year + 1].into_iter().find_map(|y| {
        let date = of_year_month_day(y, m, d)?;
        (week_year_of(cfg, date) == year).then_some(date)
    })
}
||||||| base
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

// ----- `GenericFormat.parse` (private `parser`, `DateBuilder.insert` and `DateBuilder.build`)

use lean_types::lean_std::time::date_time::DateTime;
use lean_types::lean_std::time::zoned::time_zone::{TimeZone, TimeZoneApi as _};

/// The values a format's modifiers parsed (`DateBuilder`): each modifier's last value by its
/// constructor's tag, a short zone name (`z`) apart as the abbreviation.
struct DateBuilder {
    slots: Vec<Option<Obj>>,
    zabbrev: Option<Obj>,
}

impl DateBuilder {
    fn new() -> DateBuilder {
        DateBuilder {
            slots: vec![None; 36],
            zabbrev: None,
        }
    }

    /// `DateBuilder.insert date modifier data`.
    fn insert(&mut self, modifier: &Obj, data: Obj) {
        let c = modifier.ctor().expect("a Modifier");
        // `z` (tag 30) of `ZoneName.short` (0) is the abbreviation
        if c.tag() == 30 && c.u8(0) == 0 {
            self.zabbrev = Some(data);
        } else {
            self.slots[usize::from(c.tag())] = Some(data);
        }
    }

    fn get(&self, tag: usize) -> Option<&Obj> {
        self.slots[tag].as_ref()
    }

    fn int(&self, tag: usize) -> Option<i128> {
        self.get(tag).map(int128)
    }

    /// `DateBuilder.build builder aw` (`aw`: `.only tz` when given, else `.any`): the zone from the
    /// offset and name modifiers, the year from `u`, `y` and its era, or `Y`, the hour from a
    /// 12-hour clock with its marker or from `H` or `k`, the time from `N` or `A` when given;
    /// `None` when the day does not fit the month.
    fn build(&self, aw: Option<&TimeZone>) -> Option<DateTime> {
        use super::date_time::{month_days, of_plain_date_time, plain_time_of_nanos};
        use lean_types::lean_std::time::date::plain_date::{PlainDate, PlainDateApi as _};
        use lean_types::lean_std::time::date_time::plain_date_time::{
            PlainDateTime, PlainDateTimeApi as _,
        };
        use lean_types::lean_std::time::time::plain_time::{PlainTime, PlainTimeApi as _};
        use lean_types::lean_std::time::zoned::time_zone::Offset;
        // O, X, x, Z
        let offset = [32, 33, 34, 35]
            .iter()
            .find_map(|&t| self.int(t))
            .unwrap_or(0);
        let iso = || super::zoned::offset_to_iso_string(Offset::from_obj(int_obj(offset)), true);
        // V, v, z
        let name = [29, 31, 30]
            .iter()
            .find_map(|&t| self.get(t))
            .map_or_else(iso, |s| LString::cast_ref(s).clone());
        let abbreviation = self
            .zabbrev
            .as_ref()
            .map_or_else(iso, |s| LString::cast_ref(s).clone());
        let tz = TimeZone::mk(Offset::from_obj(int_obj(offset)), name, abbreviation, false);
        // M, L; d; G (`bce` is 0)
        let month = self.int(4).or_else(|| self.int(5)).unwrap_or(0);
        let day = self.int(6).unwrap_or(0);
        let ce = self.get(0).is_none_or(|e| e.unbox() != Some(0));
        // u, then y by its era, then Y
        let year = self
            .int(1)
            .or_else(|| self.int(2).map(|y| if ce { y } else { -(y + 1) }))
            .or_else(|| self.int(9))
            .unwrap_or(0);
        // a, then b (am, pm, noon, midnight), then B (midnight, night, morning, noon, …):
        // 0 for am, 1 for pm
        let marker = self
            .get(16)
            .map(|a| a.unbox().unwrap_or(0))
            .or_else(|| {
                self.get(17)
                    .map(|b| usize::from(matches!(b.unbox(), Some(1 | 2))))
            })
            .or_else(|| {
                self.get(18)
                    .map(|b| usize::from(!matches!(b.unbox(), Some(0..=2))))
            });
        // `HourMarker.toAbsolute`
        let absolute = |m: usize, t: i128| match (m, t) {
            (0, 12) => 0,
            (0, t) => t,
            (_, 12) => 12,
            (_, t) => (t + 12).rem_euclid(24),
        };
        let hour = marker
            .and_then(|m| {
                self.int(19)
                    .map(|h| absolute(m, h))
                    .or_else(|| self.int(20).map(|k| absolute(m, k + 1)))
            })
            .or_else(|| self.int(22))
            .or_else(|| self.int(21).map(|k| k - 1))
            .unwrap_or(0);
        let minute = self.int(23).unwrap_or(0);
        let second = self.int(24).unwrap_or(0);
        let nano = self.int(27).or_else(|| self.int(25)).unwrap_or(0);
        let time = match (self.int(28), self.int(26)) {
            (Some(n), _) => plain_time_of_nanos(n),
            (None, Some(ms)) => plain_time_of_nanos(ms * 1_000_000),
            (None, None) => PlainTime::mk(
                int_obj(hour),
                int_obj(minute),
                int_obj(second),
                int_obj(nano),
            ),
        };
        let leap =
            year.rem_euclid(4) == 0 && (year.rem_euclid(100) != 0 || year.rem_euclid(400) == 0);
        if day > month_days(leap, month) {
            return None;
        }
        let date = PlainDate::mk(
            Int::cast_ref(&int_obj(year)).clone(),
            int_obj(month),
            int_obj(day),
        );
        let zone = aw.cloned().unwrap_or(tz);
        let rules = super::date_time::zone_rules_of_time_zone(&zone);
        Some(of_plain_date_time(PlainDateTime::mk(date, time), rules))
    }
}

fn int128(o: &Obj) -> i128 {
    let i = Int::cast_ref(o);
    i.to_i64()
        .map_or_else(|| i.to_string().parse().unwrap_or(0), i128::from)
}

fn int_obj(v: i128) -> Obj {
    if let Ok(v) = i64::try_from(v) {
        return Int::from_i64(v).into_obj();
    }
    // beyond 64 bits: in base 2^62
    let base = 1i128 << 62;
    Int::cast_ref(&int_obj(v.div_euclid(base)))
        .mul(&Int::from_i64(base as i64))
        .add(&Int::from_i64(v.rem_euclid(base) as i64))
        .into_obj()
}
=======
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
>>>>>>> main

<<<<<<< branch
/// `GenericFormat.parse format input` (`aw`: the format's awareness, `.only tz` or `.any`), run:
/// each literal matched, each modifier parsed into the date builder with the digits the rest of
/// the format reserves, the date built ("could not parse the date" when the fields name none),
/// then the end of the input; an error is `offset <byte>: <message>`.
pub(crate) fn generic_parse(
    format: &Obj,
    aw: Option<&TimeZone>,
    input: &str,
) -> Result<DateTime, String> {
||||||| base
/// `GenericFormat.parse format input` (`aw`: the format's awareness, `.only tz` or `.any`), run:
/// each literal matched, each modifier parsed into the date builder, the date built ("could not
/// parse the date" when it is invalid), then the end of the input; an error is
/// `offset <byte>: <message>`.
pub(crate) fn generic_parse(
    format: &Obj,
    aw: Option<&TimeZone>,
    input: &str,
) -> Result<DateTime, String> {
=======
/// `Formats.iso8601.parse input` (`format`: that format, `uuuu-MM-dd'T'HH:mm:ssXXX`), run: each
/// literal matched, each modifier parsed, the date built ("could not parse the date" when its month
/// has no such day), then the end of the input; an error is `offset <byte>: <message>`.
pub(crate) fn iso8601_parse(format: &Obj, input: &str) -> Result<DateTime, String> {
>>>>>>> main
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
<<<<<<< branch
                let reserve = reserved_digits(cell.field(1));
                let (j, v) = parse_with_r(&cfg, reserve, part.field(0), input, i)?;
                builder.insert(part.field(0), v);
||||||| base
                let (j, v) = parse_with_r(&cfg, part.field(0), input, i)?;
                builder.insert(part.field(0), v);
=======
                let (j, v) = parse_with_r(&cfg, part.field(0), input, i)?;
                values.push(v);
>>>>>>> main
                i = j;
            }
            parts = cell.field(1);
        }
<<<<<<< branch
        let Some(date) = builder.build(aw, &cfg) else {
||||||| base
        let Some(date) = builder.build(aw) else {
=======
        let [year, month, day, hour, minute, second, offset] =
            values.try_into().expect("the format's seven modifiers");
        let leap = is_leap(&Exact::of(&year));
        if exact::bounded(&day) > days_in_month(leap, exact::bounded(&month)) {
>>>>>>> main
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

#[cfg(test)]
mod tests {
    use super::*;
    use lean_types::lean_std::time::date_time::DateTimeApi as _;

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
        // v4.37: `GMT` alone is UTC, and an offset id names its offset
        assert_eq!(
            parse_gmt_offset("GMT", 0, Reason::Optional).map(|(j, v)| (j, int(&v))),
            Ok((3, 0))
        );
        assert_eq!(offset_of_zone_id("GMT+01:30:15"), Some(5415));
        assert_eq!(offset_of_zone_id("-08:00"), Some(-28800));
        assert_eq!(offset_of_zone_id("Europe/Paris"), None);
    }

    /// spec 002 FR29: names are tried in order, each only after the one before failed without
    /// consuming, and a miss reports the last name (`expected: Dec` for a month).
    #[test]
    fn names_report_the_last_alternative() {
        let months: Vec<String> = [
            "Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec",
        ]
        .iter()
        .map(|m| m.to_string())
        .collect();
        assert_eq!(parse_name("May 5", 0, &months), Ok((3, 4)));
        assert_eq!(
            parse_name("Xyz", 0, &months).unwrap_err(),
            (0, PErr::Other("expected: Dec".into()))
        );
    }

    /// spec 002 FR29, spec 036 FR5: numbers: exact widths, at-least widths, fractions padded to
    /// nanoseconds, the bounded check's message at the position after the number, and v4.37's
    /// variable widths: a run of digits less the digits the next fields reserve, and a signed
    /// four-letter year past four digits.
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
        assert_eq!(
            n(parse_var_width_num("20261214", 0, 1, Some(4))),
            Ok((4, 2026))
        );
        assert_eq!(n(parse_var_width_num("2026", 0, 1, Some(4))), Ok((1, 2)));
        assert_eq!(n(parse_var_width_num("123456", 0, 2, None)), Ok((2, 12)));
        let year = |s: &str, negative| {
            parse_four_digit_year(s, 0, negative, Some(0)).map(|(j, v)| (j, int(&v)))
        };
        assert_eq!(year("+123456", false), Ok((7, 123_456)));
        assert_eq!(year("-12345", true), Ok((6, -12_345)));
        assert_eq!(year("12345", true), Ok((4, 1234)));
        assert_eq!(
            year("-1234", false),
            Err((0, PErr::Other("condition not satisfied".into())))
        );
    }

    /// Modifier `tag` with a `Number` presentation of `padding` (a `Year`'s nullary presentations
    /// are boxed the same way: any 0, two digits 1, four digits 2).
    fn number(tag: u8, padding: usize) -> Obj {
        Obj::new_ctor(tag, [Obj::boxed(padding)], 0).finish()
    }

    /// Modifier `tag` with a `Number ⊕ Text` presentation, `inl` of `padding`.
    fn number_sum(tag: u8, padding: usize) -> Obj {
        let inl = Obj::new_ctor(0, [Obj::boxed(padding)], 0).finish();
        Obj::new_ctor(tag, [inl], 0).finish()
    }

    /// Modifier `tag` with an enumeration's presentation `v` (`Text`, `ZoneId`, `OffsetO`, …).
    fn scalar(tag: u8, v: u8) -> Obj {
        Obj::new_ctor(tag, [], 1).u8(0, v).finish()
    }

    /// `GenericFormat.parse` of `input` with the `FormatString` of `parts` (a literal for a `&str`
    /// part), `DateFormat.enUS`'s week and its extended day periods: the date and zone as
    /// `toLeanDateTimeWithZoneString` and the zone's name.
    fn parsed(parts: Vec<Result<Obj, &str>>, input: &str) -> Result<(String, String), String> {
        let string = parts.into_iter().rev().fold(Obj::boxed(0), |rest, p| {
            let part = match p {
                Ok(m) => Obj::new_ctor(1, [m], 0).finish(),
                Err(s) => Obj::new_ctor(0, [LString::new(s).into_obj()], 0).finish(),
            };
            Obj::new_ctor(1, [part, rest], 0).finish()
        });
        let periods = [
            "midnight",
            "at night",
            "in the morning",
            "noon",
            "in the afternoon",
            "in the evening",
        ];
        let symbols = Obj::new_ctor(
            0,
            std::array::from_fn::<Obj, 25, _>(|k| {
                if k == 22 {
                    periods
                        .iter()
                        .map(|s| LString::new(s))
                        .collect::<LArray<LString>>()
                        .into_obj()
                } else {
                    Obj::boxed(0)
                }
            }),
            0,
        )
        .finish();
        // `firstDayOfWeek` Sunday (tag 6), `minimalDaysInFirstWeek` 1
        let dateformat = Obj::new_ctor(0, [Obj::boxed(1), symbols], 1)
            .u8(0, 6)
            .finish();
        let config = Obj::new_ctor(0, [dateformat], 1).u8(0, 0).finish();
        let format = Obj::new_ctor(0, [config, string], 0).finish();
        let date = generic_parse(&format, None, input)?;
        Ok((
            super::super::format::to_lean_date_time_with_zone_string(date.clone())
                .as_str()
                .to_string(),
            date.timezone().name().as_str().to_string(),
        ))
    }

    /// spec 036 FR5: `GenericFormat.parse` at Lean v4.37, each answer stock Lean v4.37.0's
    /// (tests/lean/compat/v4_37/std_time_format_basic.lean): adjacent numeric fields split a run of
    /// digits, a signed four-letter year reads past four digits, the week-based year places the week
    /// fields and a month and day, a day of the year, the night's marker by the hour, `k` 24 as
    /// midnight, and the offset of an offset-only zone id.
    #[test]
    fn dates_parse_as_lean_v4_37_parses_them() {
        let date = |s: &str| Ok((format!("{s}T00:00:00.000000000Z"), "+00:00".to_string()));
        let ymd = || vec![Ok(number_sum(4, 2)), Err("-"), Ok(number(6, 2))];
        let u_md = |input: &str| {
            parsed(
                vec![Ok(number(1, 0)), Ok(number_sum(4, 2)), Ok(number(6, 2))],
                input,
            )
        };
        assert_eq!(u_md("20261214"), date("2026-12-14"));
        assert_eq!(u_md("123451214"), date("+12345-12-14"));
        assert_eq!(
            u_md("1214"),
            Err("offset 3: need a natural number in the interval of 1 to 12".into())
        );
        let four = |tag: u8, input: &str| {
            let mut parts = vec![Ok(number(tag, 2)), Err("-")];
            parts.extend(ymd());
            parsed(parts, input)
        };
        assert_eq!(four(1, "+12345-01-02"), date("+12345-01-02"));
        assert_eq!(four(1, "-0044-03-15"), date("-0044-03-15"));
        assert_eq!(
            four(2, "-1234-01-01"),
            Err("offset 0: condition not satisfied".into())
        );
        assert_eq!(four(9, "2025-12-31"), date("2024-12-31"));
        let week = |input: &str, weekday: bool| {
            let mut parts = vec![Ok(number(9, 2)), Err("-W"), Ok(number(10, 2))];
            if weekday {
                parts.extend([Err("-"), Ok(number_sum(13, 1))]);
            }
            parsed(parts, input)
        };
        assert_eq!(week("2026-W51-2", true), date("2026-12-14"));
        assert_eq!(week("2026-W01", false), date("2025-12-28"));
        assert_eq!(
            week("2026-W53", false),
            Err("offset 8: could not parse the date".into())
        );
        let ordinal =
            |input: &str| parsed(vec![Ok(number(1, 2)), Err("-"), Ok(number(3, 3))], input);
        assert_eq!(ordinal("2024-366"), date("2024-12-31"));
        assert_eq!(
            ordinal("2023-366"),
            Err("offset 8: could not parse the date".into())
        );
        let time = |s: &str| {
            Ok((
                format!("0000-01-01T{s}:00.000000000Z"),
                "+00:00".to_string(),
            ))
        };
        let night = |input: &str| {
            parsed(
                vec![
                    Ok(number(19, 2)),
                    Err(":"),
                    Ok(number(23, 2)),
                    Err(" "),
                    Ok(scalar(18, 0)),
                ],
                input,
            )
        };
        assert_eq!(night("10:00 at night"), time("22:00"));
        assert_eq!(night("02:00 at night"), time("02:00"));
        assert_eq!(
            parsed(
                vec![Ok(number(21, 2)), Err(":"), Ok(number(23, 2))],
                "24:00"
            ),
            time("00:00")
        );
        let zoned = |zone: Obj, input: &str| {
            let mut parts = vec![Ok(number(1, 2)), Err("-")];
            parts.extend(ymd());
            parts.extend([Err(" "), Ok(zone)]);
            parsed(parts, input)
        };
        let at = |offset: &str, name: &str| {
            Ok((
                format!("2026-01-01T00:00:00.000000000{offset}"),
                name.to_string(),
            ))
        };
        assert_eq!(
            zoned(scalar(29, 2), "2026-01-01 GMT+05:30"),
            at("+05:30", "GMT+05:30")
        );
        assert_eq!(
            zoned(scalar(29, 2), "2026-01-01 Greenwich Mean Time"),
            at("Z", "Greenwich Mean Time")
        );
        assert_eq!(
            zoned(scalar(30, 0), "2026-01-01 -08:00"),
            at("-08:00", "-08:00")
        );
        assert_eq!(
            zoned(scalar(32, 0), "2026-01-01 GMT+1:30:15"),
            at("+01:30:15", "+01:30:15")
        );
        assert_eq!(
            zoned(scalar(34, 2), "2026-01-01 +01:30:15"),
            at("+01:30:15", "+01:30:15")
        );
    }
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
