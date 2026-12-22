//! `Std.Time.Format` (src/Std/Time/Format.lean) with the format engine of
//! src/Std/Time/Format/Basic.lean, Modifier.lean and DateFormat.lean: the format strings'
//! parser (`GenericFormat.spec`), the formatter of a `DateTime` (`GenericFormat.format`, US
//! English symbols, weeks starting on Sunday with at least one day in the first) and the
//! `MM-dd-uuuu` and `uuuu-MM-dd` date parsers, with Lean's own error messages (`offset N: …`).
//! The date arithmetic is Std/Time/Date/PlainDate.lean's.

use super::duration::BILLION;
use super::exact::{Exact, bounded};
use lean_obj::{Int, LString, LThunk, Obj, Value as _};
use lean_types::OptionApi as _;
use lean_types::init::prelude::{Except, ExceptApi as _};
use lean_types::lean_std::time::date::plain_date::{PlainDate, PlainDateApi as _};
use lean_types::lean_std::time::date_time::plain_date_time::{
    PlainDateTime, PlainDateTimeApi as _,
};
use lean_types::lean_std::time::date_time::{DateTime, DateTimeApi as _};
use lean_types::lean_std::time::time::plain_time::{PlainTime, PlainTimeApi as _};
use lean_types::lean_std::time::zoned::time_zone::{OffsetApi as _, TimeZone, TimeZoneApi as _};

// ----- Modifier.lean

/// `Text`: a text field's length.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Text {
    Short,
    Full,
    Narrow,
    TwoLetterShort,
}

/// `Text.classify`.
fn text(n: usize) -> Option<Text> {
    match n {
        0..=3 => Some(Text::Short),
        4 => Some(Text::Full),
        5 => Some(Text::Narrow),
        _ => None,
    }
}

/// `Number ⊕ Text`.
#[derive(Clone, Copy, PartialEq, Debug)]
enum NumText {
    Num(usize),
    Text(Text),
}

/// `classifyNumberText`.
fn num_text(n: usize) -> Option<NumText> {
    if n < 3 {
        Some(NumText::Num(n))
    } else {
        text(n).map(NumText::Text)
    }
}

/// `classifyWeekdayNumberText`.
fn weekday_num_text(n: usize) -> Option<NumText> {
    match n {
        0..=2 => Some(NumText::Num(n)),
        6 => Some(NumText::Text(Text::TwoLetterShort)),
        _ => text(n).map(NumText::Text),
    }
}

/// `classifyStandaloneWeekdayNumberText`.
fn standalone_weekday_num_text(n: usize) -> Option<NumText> {
    match n {
        1 => Some(NumText::Num(1)),
        6 => Some(NumText::Text(Text::TwoLetterShort)),
        n if n >= 3 => text(n).map(NumText::Text),
        _ => None,
    }
}

/// `classifyWeekdayText`.
fn weekday_text(n: usize) -> Option<Text> {
    if n == 6 {
        Some(Text::TwoLetterShort)
    } else {
        text(n)
    }
}

/// `Fraction`: `None` is `nano`, `Some(n)` truncated to `n` digits.
fn fraction(n: usize) -> Option<Option<usize>> {
    match n {
        0..=8 => Some(Some(n)),
        9 => Some(None),
        _ => None,
    }
}

/// `Year`.
#[derive(Clone, Copy, PartialEq, Debug)]
enum YearFmt {
    Any,
    TwoDigit,
    FourDigit,
    Extended(usize),
}

/// `Year.classify`.
fn year(n: usize) -> Option<YearFmt> {
    match n {
        1 => Some(YearFmt::Any),
        2 => Some(YearFmt::TwoDigit),
        4 => Some(YearFmt::FourDigit),
        n if n > 4 || n == 3 => Some(YearFmt::Extended(n)),
        _ => None,
    }
}

/// `OffsetX`, `OffsetO` and `OffsetZ`, as the cases of their formatting.
#[derive(Clone, Copy, PartialEq, Debug)]
enum OffsetX {
    Hour,
    HourMinute,
    HourMinuteColon,
    HourMinuteSecond,
    HourMinuteSecondColon,
}

fn offset_x(n: usize) -> Option<OffsetX> {
    match n {
        1 => Some(OffsetX::Hour),
        2 => Some(OffsetX::HourMinute),
        3 => Some(OffsetX::HourMinuteColon),
        4 => Some(OffsetX::HourMinuteSecond),
        5 => Some(OffsetX::HourMinuteSecondColon),
        _ => None,
    }
}

#[derive(Clone, Copy, PartialEq, Debug)]
enum OffsetZ {
    HourMinute,
    Full,
    HourMinuteSecondColon,
}

fn offset_z(n: usize) -> Option<OffsetZ> {
    match n {
        1..=3 => Some(OffsetZ::HourMinute),
        4 => Some(OffsetZ::Full),
        5 => Some(OffsetZ::HourMinuteSecondColon),
        _ => None,
    }
}

/// `Modifier`: a pattern letter and its presentation (`ZoneId`'s `unknown`, `short` and `full`
/// are 0, 1, 2; `ZoneName`'s and `OffsetO`'s `short` and `full` are `false` and `true`).
#[derive(Clone, Copy, PartialEq, Debug)]
enum Modifier {
    G(Text),
    U(YearFmt),
    LowerY(YearFmt),
    UpperY(YearFmt),
    UpperD(usize),
    UpperM(NumText),
    UpperL(NumText),
    LowerD(usize),
    UpperQ(NumText),
    LowerQ(NumText),
    LowerW(usize),
    UpperW(usize),
    UpperE(Text),
    LowerE(NumText),
    LowerC(NumText),
    UpperF(usize),
    LowerA(Text),
    LowerB(Text),
    UpperB(Text),
    LowerH(usize),
    UpperK(usize),
    LowerK(usize),
    UpperH(usize),
    LowerM(usize),
    LowerS(usize),
    UpperS(Option<usize>),
    UpperA(usize),
    LowerN(usize),
    UpperN(usize),
    UpperV(u8),
    LowerZ(bool),
    LowerV(bool),
    UpperO(bool),
    UpperX(OffsetX),
    LowerX(OffsetX),
    UpperZ(OffsetZ),
}

/// A `Std.Internal.Parsec` failure: the byte offset and the message (`offset N: …` once run).
struct ParseError {
    at: usize,
    msg: String,
}

fn err<T>(at: usize, msg: impl Into<String>) -> Result<T, ParseError> {
    Err(ParseError {
        at,
        msg: msg.into(),
    })
}

/// `parseModifier` at byte `at` of `s`: `None` when the character there is no pattern letter
/// (the parser fails without consuming), else the modifier and the offset after its letters, or
/// `parseMod`'s failure after them.
fn parse_modifier(s: &str, at: usize) -> Option<Result<(Modifier, usize), ParseError>> {
    let c = s[at..].chars().next()?;
    if !"GyYuDMLdQqwWEecFabBhKkHmsSAnNVzvOXxZ".contains(c) {
        return None;
    }
    let len = s[at..].chars().take_while(|&d| d == c).count();
    let end = at + len;
    let invalid = || err(end, format!("invalid quantity of characters for '{c}'"));
    let max = |m: usize| if len <= m { Some(len) } else { None };
    let single = || if len == 1 { Some(1) } else { None };
    let m: Option<Modifier> = match c {
        'G' => text(len).map(Modifier::G),
        'y' => year(len).map(Modifier::LowerY),
        'Y' => year(len).map(Modifier::UpperY),
        'u' => year(len).map(Modifier::U),
        'D' => max(3).map(Modifier::UpperD),
        'M' => num_text(len).map(Modifier::UpperM),
        'L' => num_text(len).map(Modifier::UpperL),
        'd' => max(2).map(Modifier::LowerD),
        'Q' => num_text(len).map(Modifier::UpperQ),
        'q' => num_text(len).map(Modifier::LowerQ),
        'w' => max(2).map(Modifier::LowerW),
        'W' => single().map(Modifier::UpperW),
        'E' => weekday_text(len).map(Modifier::UpperE),
        'e' => weekday_num_text(len).map(Modifier::LowerE),
        'c' => standalone_weekday_num_text(len).map(Modifier::LowerC),
        'F' => single().map(Modifier::UpperF),
        'a' => text(len).map(Modifier::LowerA),
        'b' => text(len).map(Modifier::LowerB),
        'B' => text(len).map(Modifier::UpperB),
        'h' => max(2).map(Modifier::LowerH),
        'K' => max(2).map(Modifier::UpperK),
        'k' => max(2).map(Modifier::LowerK),
        'H' => max(2).map(Modifier::UpperH),
        'm' => max(2).map(Modifier::LowerM),
        's' => max(2).map(Modifier::LowerS),
        'S' => fraction(len).map(Modifier::UpperS),
        'A' => Some(Modifier::UpperA(len)),
        'n' => Some(Modifier::LowerN(len)),
        'N' => Some(Modifier::UpperN(len)),
        'V' => {
            return Some(match len {
                1 => Ok((Modifier::UpperV(0), end)),
                2 => Ok((Modifier::UpperV(1), end)),
                _ => err(
                    end,
                    format!("invalid quantity of characters for '{c}': must be 1 or 2"),
                ),
            });
        }
        'z' => match len {
            0..=3 => Some(Modifier::LowerZ(false)),
            4 => Some(Modifier::LowerZ(true)),
            _ => None,
        },
        'v' => match len {
            1 => Some(Modifier::LowerV(false)),
            4 => Some(Modifier::LowerV(true)),
            _ => None,
        },
        'O' => match len {
            1 => Some(Modifier::UpperO(false)),
            4 => Some(Modifier::UpperO(true)),
            _ => None,
        },
        'X' => offset_x(len).map(Modifier::UpperX),
        'x' => offset_x(len).map(Modifier::LowerX),
        'Z' => offset_z(len).map(Modifier::UpperZ),
        _ => unreachable!("a pattern letter"),
    };
    Some(match m {
        Some(m) => Ok((m, end)),
        None => invalid(),
    })
}

/// `FormatPart`.
#[derive(Clone, PartialEq, Debug)]
enum Part {
    Lit(String),
    Mod(Modifier),
}

/// `parseFormatPart` at byte `at`: `Ok(None)` when no alternative applies (none consumed).
fn parse_format_part(s: &str, at: usize) -> Result<Option<(Part, usize)>, ParseError> {
    if let Some(r) = parse_modifier(s, at) {
        let (m, end) = r?;
        return Ok(Some((Part::Mod(m), end)));
    }
    let rest = &s[at..];
    let Some(c) = rest.chars().next() else {
        return Ok(None);
    };
    match c {
        // `pchar '\\' *> any`: the next character, whatever it is
        '\\' => {
            let after = at + 1;
            match s[after..].chars().next() {
                Some(d) => Ok(Some((Part::Lit(d.to_string()), after + d.len_utf8()))),
                None => err(after, "unexpected end of input"),
            }
        }
        // a quoted literal: one character or more up to the closing quote
        '"' | '\'' => {
            let start = at + 1;
            let body: usize = s[start..]
                .chars()
                .take_while(|&d| d != c)
                .map(char::len_utf8)
                .sum();
            if body == 0 {
                // `many1Chars (satisfy …)` fails at its first character (`attempt`), or at the end
                return if start == s.len() {
                    err(start, "unexpected end of input")
                } else {
                    err(start, "condition not satisfied")
                };
            }
            let close = start + body;
            if close == s.len() {
                return err(close, "unexpected end of input");
            }
            Ok(Some((Part::Lit(s[start..close].to_string()), close + 1)))
        }
        // a run of characters that are no letters and no quotes
        _ => {
            let len: usize = rest
                .chars()
                .take_while(|&d| !d.is_ascii_alphabetic() && d != '\'' && d != '"')
                .map(char::len_utf8)
                .sum();
            if len == 0 {
                Ok(None)
            } else {
                Ok(Some((Part::Lit(rest[..len].to_string()), at + len)))
            }
        }
    }
}

/// `specParse s` (`specParser.run s`): the format's parts, or `offset N: msg`.
fn spec_parse(s: &str) -> Result<Vec<Part>, String> {
    let mut parts = Vec::new();
    let mut at = 0;
    loop {
        match parse_format_part(s, at) {
            Ok(Some((p, end))) => {
                parts.push(p);
                at = end;
            }
            Ok(None) => break,
            Err(e) => return Err(format!("offset {}: {}", e.at, e.msg)),
        }
    }
    if at < s.len() {
        return Err(format!("offset {at}: expected end of input"));
    }
    Ok(parts)
}

// ----- DateFormat.lean: `DateFormatSymbols.enUS`

const MONTH_LONG: [&str; 12] = [
    "January",
    "February",
    "March",
    "April",
    "May",
    "June",
    "July",
    "August",
    "September",
    "October",
    "November",
    "December",
];
const MONTH_SHORT: [&str; 12] = [
    "Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec",
];
const MONTH_NARROW: [&str; 12] = ["J", "F", "M", "A", "M", "J", "J", "A", "S", "O", "N", "D"];
const WEEKDAY_LONG: [&str; 7] = [
    "Monday",
    "Tuesday",
    "Wednesday",
    "Thursday",
    "Friday",
    "Saturday",
    "Sunday",
];
const WEEKDAY_SHORT: [&str; 7] = ["Mon", "Tue", "Wed", "Thu", "Fri", "Sat", "Sun"];
const WEEKDAY_NARROW: [&str; 7] = ["M", "T", "W", "T", "F", "S", "S"];
const WEEKDAY_TWO_LETTER: [&str; 7] = ["Mo", "Tu", "We", "Th", "Fr", "Sa", "Su"];
const ERA_SHORT: [&str; 2] = ["BC", "AD"];
const ERA_LONG: [&str; 2] = ["Before Christ", "Anno Domini"];
const ERA_NARROW: [&str; 2] = ["B", "A"];
const QUARTER_SHORT: [&str; 4] = ["Q1", "Q2", "Q3", "Q4"];
const QUARTER_LONG: [&str; 4] = ["1st quarter", "2nd quarter", "3rd quarter", "4th quarter"];
const QUARTER_NARROW: [&str; 4] = ["1", "2", "3", "4"];
/// `dayPeriod{Short,Long,Narrow}`: am, pm, noon, midnight.
const DAY_PERIOD_SHORT: [&str; 4] = ["AM", "PM", "noon", "midnight"];
const DAY_PERIOD_LONG: [&str; 4] = ["ante meridiem", "post meridiem", "noon", "midnight"];
const DAY_PERIOD_NARROW: [&str; 4] = ["a", "p", "n", "mi"];
/// `extendedDayPeriod{Short,Long,Narrow}`: midnight, night, morning, noon, afternoon, evening.
const EXT_PERIOD_SHORT: [&str; 6] = [
    "midnight",
    "at night",
    "in the morning",
    "noon",
    "in the afternoon",
    "in the evening",
];
const EXT_PERIOD_NARROW: [&str; 6] = ["mi", "night", "morning", "n", "afternoon", "evening"];
/// `DateFormat.enUS.firstDayOfWeek` (Sunday, ordinal 7) and `minimalDaysInFirstWeek`.
const FIRST_DAY: i64 = 7;
const MIN_DAYS: i64 = 1;

// ----- Std/Time/Date/PlainDate.lean (month and day 1-based, weekdays 1 for Monday to 7 for Sunday)

/// `Year.Offset.isLeap`.
pub(crate) fn is_leap(y: &Exact) -> bool {
    // a year's leap rule repeats every 400 years
    let y = y.emod(400);
    y % 4 == 0 && (y % 100 != 0 || y == 0)
}

/// `Month.Ordinal.days`.
pub(crate) fn days_in_month(leap: bool, m: i64) -> i64 {
    match m {
        2 => {
            if leap {
                29
            } else {
                28
            }
        }
        4 | 6 | 9 | 11 => 30,
        _ => 31,
    }
}

/// `PlainDate.toEpochDay`. Lean's `(if y ≥ 0 then y else y - 399).tdiv 400` is `y`'s `ediv`, and
/// what the era leaves of `y` its `emod`.
pub(crate) fn to_epoch_day(y: &Exact, m: i64, d: i64) -> Exact {
    let y = y - i64::from(m <= 2);
    let era = y.ediv(400);
    let yoe = y.emod(400);
    let doy = (153 * (m + if m > 2 { -3 } else { 9 }) + 2) / 5 + d - 1;
    let doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;
    era * 146_097 + (doe - 719_468)
}

/// `Bounded.LE.ofNatWrapping v` into `[lo, hi]`.
fn wrap(v: &Exact, lo: i64, hi: i64) -> i64 {
    (v - lo).emod(hi - lo + 1) + lo
}

/// `PlainDate.weekday`'s ordinal, of the date `days` after 1970-01-01.
fn weekday_of_day(days: &Exact) -> i64 {
    let res = if *days >= -4 {
        (days + 4).emod(7)
    } else {
        (days + 5).emod(7) + 6
    };
    wrap(&res.into(), 1, 7)
}

/// `PlainDate.weekday`'s ordinal.
pub(crate) fn weekday(y: &Exact, m: i64, d: i64) -> i64 {
    weekday_of_day(&to_epoch_day(y, m, d))
}

/// `PlainDate.dayOfYear` (`ValidDate.dayOfYear`).
fn day_of_year(y: &Exact, m: i64, d: i64) -> i64 {
    let leap = is_leap(y);
    (1..m).map(|k| days_in_month(leap, k)).sum::<i64>() + d
}

/// `startOfWeekBasedYear year firstDay minimalDays`, as an epoch day.
<<<<<<< branch
pub(crate) fn start_of_week_based_year(y: i64, first: i64, min_days: i64) -> i64 {
||||||| base
fn start_of_week_based_year(y: i64, first: i64, min_days: i64) -> i64 {
=======
fn start_of_week_based_year(y: &Exact, first: i64, min_days: i64) -> Exact {
>>>>>>> main
    let jan1 = to_epoch_day(y, 1, 1);
    // `localizedDayOfWeek`: `(weekday - firstDay) emod 7`
    let local = (weekday_of_day(&jan1) - first).rem_euclid(7);
    let days_in_new_year_week = 7 - local;
    let week_start = jan1 - local;
    if days_in_new_year_week >= min_days {
        week_start
    } else {
        week_start + 7
    }
}

/// `PlainDate.weekOfYear`.
fn week_of_year(y: &Exact, m: i64, d: i64, first: i64, min_days: i64) -> i64 {
    let day = to_epoch_day(y, m, d);
    let this = start_of_week_based_year(y, first, min_days);
    let interval = if day < this {
        day - start_of_week_based_year(&(y - 1), first, min_days)
    } else if day >= start_of_week_based_year(&(y + 1), first, min_days) {
        return 1;
    } else {
        day - this
    };
    wrap(&interval, 0, 370) / 7 + 1
}

/// `PlainDate.weekYear`.
<<<<<<< branch
pub(crate) fn week_year(y: i64, m: i64, d: i64, first: i64, min_days: i64) -> i64 {
||||||| base
fn week_year(y: i64, m: i64, d: i64, first: i64, min_days: i64) -> i64 {
=======
fn week_year(y: &Exact, m: i64, d: i64, first: i64, min_days: i64) -> Exact {
>>>>>>> main
    let day = to_epoch_day(y, m, d);
    if day < start_of_week_based_year(y, first, min_days) {
        y - 1
    } else if day >= start_of_week_based_year(&(y + 1), first, min_days) {
        y + 1
    } else {
        y.clone()
    }
}

/// `PlainDate.weekOfMonth`.
fn week_of_month(y: &Exact, m: i64, d: i64, first: i64) -> i64 {
    let day1 = weekday(y, m, 1);
    let offset = (day1 - first + 7).rem_euclid(7);
    (d - 1 + offset).div_euclid(7) + 1
}

// ----- Basic.lean's pretty printer (Lean v4.37.0)

/// `leftPadAscii n '0' s`, of a number's digits.
fn left_pad(n: usize, s: &str) -> String {
    let mut out = "0".repeat(n.saturating_sub(s.len()));
    out.push_str(s);
    out
}

<<<<<<< branch
/// `pad size n`: `n` with at least `size` digits, zero-padded on the left, after its sign.
fn pad(size: usize, n: i128) -> String {
    let digits = left_pad(size, &n.unsigned_abs().to_string());
    if n < 0 { format!("-{digits}") } else { digits }
}

/// `padFourDigitYear n`: a four-letter year field, with an explicit `+` before a year of more than
/// four digits (which tells the parser to read past four digits).
fn pad_four_digit_year(n: i128) -> String {
    if n > 9999 { format!("+{n}") } else { pad(4, n) }
}

/// `Offset.toIsoString offset colon`.
fn iso(offset: i64, colon: bool) -> String {
    super::zoned::iso_offset(offset.into(), colon)
}

/// `formatOffsetX offset format`: the `x` forms (`X` the same, except `Z` for UTC), the seconds
/// only in the two longest (`dropSeconds`: `tdiv 60 * 60`, the sign kept), and the hour alone in the
/// shortest when the minutes are zero.
fn format_offset_x(offset: i64, x: OffsetX) -> String {
    let minutes_only = offset / 60 * 60;
    match x {
        OffsetX::Hour => {
            let hour_minute = iso(minutes_only, false);
            if offset.unsigned_abs() / 60 % 60 == 0 {
                hour_minute[..hour_minute.len() - 2].to_string()
            } else {
                hour_minute
            }
        }
        OffsetX::HourMinute => iso(minutes_only, false),
        OffsetX::HourMinuteColon => iso(minutes_only, true),
        OffsetX::HourMinuteSecond => iso(offset, false),
        OffsetX::HourMinuteSecondColon => iso(offset, true),
||||||| base
/// `pad size n` (`cut` false: a longer number is kept whole).
fn pad(size: usize, n: i128) -> String {
    let (sign, n) = if n < 0 { ("-", -n) } else { ("", n) };
    let num = n.to_string();
    if num.len() > size {
        format!("{sign}{num}")
    } else {
        format!("{sign}{}", left_pad(size, &num))
=======
/// `pad size n` (`cut` false: a longer number is kept whole).
fn pad(size: usize, n: impl Into<Exact>) -> String {
    let (neg, n) = n.into().sign_and_magnitude();
    let mut out = left_pad(size, &n.digits());
    if neg {
        out.insert(0, '-');
>>>>>>> main
    }
    out
}

/// An offset's sign and the hour, minute and second of its magnitude (`PlainTime.ofSeconds`, which
/// wraps around the day).
fn offset_time(offset: &Exact) -> (&'static str, (i64, i64, i64)) {
    let (neg, t) = offset.sign_and_magnitude();
    let s = t.emod(86_400);
    (if neg { "-" } else { "+" }, (s / 3600, s / 60 % 60, s % 60))
}

<<<<<<< branch
/// `formatGmtOffset offset`: `GMT` and the offset, or a bare `GMT` for UTC.
fn format_gmt_offset(offset: i64) -> String {
    if offset == 0 {
        "GMT".to_string()
    } else {
        format!("GMT{}", iso(offset, true))
||||||| base
/// `toIsoString offset withMinutes withSeconds colon` (`Reason`: 0 yes, 1 no, 2 optional).
fn to_iso_string(offset: i64, with_minutes: u8, with_seconds: u8, colon: bool) -> String {
    let (sign, t) = if offset >= 0 {
        ("+", offset)
    } else {
        ("-", -offset)
    };
    // `PlainTime.ofSeconds`
    let (h, m, s) = (t / 3600 % 24, t / 60 % 60, t % 60);
    let p2 = |v: i64| left_pad(2, &v.to_string());
    let mut out = format!("{sign}{}", p2(h));
    let sep = if colon { ":" } else { "" };
    if with_minutes == 0 || (with_minutes == 2 && m != 0) {
        out.push_str(&format!("{sep}{}", p2(m)));
    }
    if with_seconds == 0 || (with_seconds == 2 && s != 0) {
        out.push_str(&format!("{sep}{}", p2(s)));
=======
/// `toIsoString offset withMinutes withSeconds colon` (`Reason`: 0 yes, 1 no, 2 optional).
fn to_iso_string(offset: &Exact, with_minutes: u8, with_seconds: u8, colon: bool) -> String {
    let (sign, (h, m, s)) = offset_time(offset);
    let p2 = |v: i64| left_pad(2, &v.to_string());
    let mut out = format!("{sign}{}", p2(h));
    let sep = if colon { ":" } else { "" };
    if with_minutes == 0 || (with_minutes == 2 && m != 0) {
        out.push_str(&format!("{sep}{}", p2(m)));
    }
    if with_seconds == 0 || (with_seconds == 2 && s != 0) {
        out.push_str(&format!("{sep}{}", p2(s)));
>>>>>>> main
    }
}

/// The fields of a `DateTime` the formatter reads (its local date and time, its zone).
struct Fields {
    y: Exact,
    m: i64,
    d: i64,
    hour: i64,
    minute: i64,
    second: i64,
    nano: i64,
    offset: Exact,
    name: String,
    abbreviation: String,
}

impl Fields {
    fn of(dt: &DateTime) -> Fields {
        let pdt: &PlainDateTime = LThunk::<PlainDateTime>::cast_ref(dt.date().as_obj()).get();
        let date: &PlainDate = pdt.date();
        let time: &PlainTime = pdt.time();
        let tz: &TimeZone = dt.timezone();
        Fields {
            y: Exact::of(date.year().as_obj()),
            m: bounded(date.month()),
            d: bounded(date.day()),
            hour: bounded(time.hour()),
            minute: bounded(time.minute()),
            second: bounded(time.second()),
            nano: bounded(time.nanosecond()),
            offset: Exact::of(tz.offset().second().as_obj()),
            name: tz.name().as_str().to_string(),
            abbreviation: tz.abbreviation().as_str().to_string(),
        }
    }

    /// `zoneLabel label offset`: the zone's name or abbreviation, or `GMT` and the offset when it is
    /// an offset-only zone's.
    fn zone_text(&self, s: &str) -> String {
        if s.starts_with('+') || s.starts_with('-') {
<<<<<<< branch
            format!("GMT{}", iso(self.offset, true))
||||||| base
            format!("GMT{}", to_iso_string(self.offset, 0, 1, true))
=======
            format!("GMT{}", to_iso_string(&self.offset, 0, 1, true))
>>>>>>> main
        } else {
            s.to_string()
        }
    }
}

/// `AM`, then `PM` (`markerNames`: short and two letters, full, narrow).
const MARKER_SHORT: [&str; 2] = ["AM", "PM"];
const MARKER_LONG: [&str; 2] = ["ante meridiem", "post meridiem"];
const MARKER_NARROW: [&str; 2] = ["a", "p"];

/// `formatWith dateformat modifier (fieldValue? dateformat date time zone modifier)`, for
/// `DateFormat.enUS` and a `DateTime`'s every part.
fn format_modifier(m: Modifier, f: &Fields) -> String {
<<<<<<< branch
    let (y, mo, d) = (f.y, f.m, f.d);
    let year_of_era = |v: i64| if v <= 0 { -v + 1 } else { v };
    let fmt_year = |fmt: YearFmt, v: i64| match fmt {
        YearFmt::Any => pad(0, v.into()),
        YearFmt::TwoDigit => pad(2, v.rem_euclid(100).into()),
        YearFmt::FourDigit => pad_four_digit_year(v.into()),
        YearFmt::Extended(n) => pad(n, v.into()),
||||||| base
    let (y, mo, d) = (f.y, f.m, f.d);
    let year_of_era = |v: i64| if v <= 0 { -v + 1 } else { v };
    let fmt_year = |fmt: YearFmt, v: i64| match fmt {
        YearFmt::Any => pad(0, v.into()),
        YearFmt::TwoDigit => pad(2, v.rem_euclid(100).into()),
        YearFmt::FourDigit => pad(4, v.into()),
        YearFmt::Extended(n) => pad(n, v.into()),
=======
    let (y, mo, d) = (&f.y, f.m, f.d);
    let year_of_era = |v: &Exact| if *v <= 0 { -v + 1 } else { v.clone() };
    let fmt_year = |fmt: YearFmt, v: &Exact| match fmt {
        YearFmt::Any => pad(0, v),
        YearFmt::TwoDigit => pad(2, v.emod(100)),
        YearFmt::FourDigit => pad(4, v),
        YearFmt::Extended(n) => pad(n, v),
>>>>>>> main
    };
    let era = usize::from(*y >= 1);
    let quarter = (mo - 1).div_euclid(3) + 1;
<<<<<<< branch
    let wd = weekday(y, mo, d);
    let wdi = (wd - 1) as usize;
    // `monthNames`, `quarterNames` (short, full, narrow, two letters)
    let num_text = |nt: NumText, v: i64, names: [&[&str]; 4]| match nt {
        NumText::Num(p) => pad(p, v.into()),
        NumText::Text(t) => {
            let names = match t {
                Text::Short => names[0],
                Text::Full => names[1],
                Text::Narrow => names[2],
                Text::TwoLetterShort => names[3],
            };
            names[(v - 1) as usize].to_string()
        }
||||||| base
    let wd = weekday(y, mo, d);
    let wdi = (wd - 1) as usize;
    let num_text = |nt: NumText, v: i64, names: [&[&str]; 3], two: &dyn Fn() -> String| match nt {
        NumText::Num(p) => pad(p, v.into()),
        NumText::Text(Text::Short) => names[0][(v - 1) as usize].to_string(),
        NumText::Text(Text::Full) => names[1][(v - 1) as usize].to_string(),
        NumText::Text(Text::Narrow) => names[2][(v - 1) as usize].to_string(),
        NumText::Text(Text::TwoLetterShort) => two(),
=======
    // Monday 1 … Sunday 7
    let wd = || weekday(y, mo, d);
    let num_text = |nt: NumText, v: i64, names: [&[&str]; 3], two: &dyn Fn() -> String| match nt {
        NumText::Num(p) => pad(p, v),
        NumText::Text(Text::Short) => names[0][(v - 1) as usize].to_string(),
        NumText::Text(Text::Full) => names[1][(v - 1) as usize].to_string(),
        NumText::Text(Text::Narrow) => names[2][(v - 1) as usize].to_string(),
        NumText::Text(Text::TwoLetterShort) => two(),
>>>>>>> main
    };
<<<<<<< branch
    // `weekdayNames`
    let weekday_text = |t: Text| match t {
        Text::Short => WEEKDAY_SHORT[wdi],
        Text::Full => WEEKDAY_LONG[wdi],
        Text::Narrow => WEEKDAY_NARROW[wdi],
        Text::TwoLetterShort => WEEKDAY_TWO_LETTER[wdi],
||||||| base
    let weekday_text = |t: Text| match t {
        Text::Short => WEEKDAY_SHORT[wdi],
        Text::Full => WEEKDAY_LONG[wdi],
        Text::Narrow => WEEKDAY_NARROW[wdi],
        Text::TwoLetterShort => WEEKDAY_TWO_LETTER[wdi],
=======
    let weekday_text = |t: Text| {
        let names = match t {
            Text::Short => &WEEKDAY_SHORT,
            Text::Full => &WEEKDAY_LONG,
            Text::Narrow => &WEEKDAY_NARROW,
            Text::TwoLetterShort => &WEEKDAY_TWO_LETTER,
        };
        names[(wd() - 1) as usize]
>>>>>>> main
    };
    let midnight = f.hour == 0 && f.minute == 0 && f.second == 0;
    let noon = f.hour == 12 && f.minute == 0 && f.second == 0;
    match m {
        Modifier::G(t) => match t {
            Text::Full => ERA_LONG[era],
            Text::Narrow => ERA_NARROW[era],
            Text::Short | Text::TwoLetterShort => ERA_SHORT[era],
        }
        .to_string(),
        Modifier::LowerY(fmt) => fmt_year(fmt, &year_of_era(y)),
        Modifier::U(fmt) => fmt_year(fmt, y),
<<<<<<< branch
        Modifier::UpperY(fmt) => fmt_year(fmt, week_year(y, mo, d, FIRST_DAY, MIN_DAYS)),
        Modifier::UpperD(p) => pad(p, day_of_year(y, mo, d).into()),
        Modifier::UpperM(nt) | Modifier::UpperL(nt) => num_text(
            nt,
            mo,
            [&MONTH_SHORT, &MONTH_LONG, &MONTH_NARROW, &MONTH_SHORT],
        ),
        Modifier::LowerD(p) => pad(p, d.into()),
||||||| base
        Modifier::UpperY(fmt) => {
            fmt_year(fmt, year_of_era(week_year(y, mo, d, FIRST_DAY, MIN_DAYS)))
        }
        Modifier::UpperD(p) => pad(p, day_of_year(y, mo, d).into()),
        Modifier::UpperM(nt) | Modifier::UpperL(nt) => {
            num_text(nt, mo, [&MONTH_SHORT, &MONTH_LONG, &MONTH_NARROW], &|| {
                MONTH_SHORT[(mo - 1) as usize].to_string()
            })
        }
        Modifier::LowerD(p) => pad(p, d.into()),
=======
        Modifier::UpperY(fmt) => {
            fmt_year(fmt, &year_of_era(&week_year(y, mo, d, FIRST_DAY, MIN_DAYS)))
        }
        Modifier::UpperD(p) => pad(p, day_of_year(y, mo, d)),
        Modifier::UpperM(nt) | Modifier::UpperL(nt) => {
            num_text(nt, mo, [&MONTH_SHORT, &MONTH_LONG, &MONTH_NARROW], &|| {
                MONTH_SHORT[(mo - 1) as usize].to_string()
            })
        }
        Modifier::LowerD(p) => pad(p, d),
>>>>>>> main
        Modifier::UpperQ(nt) | Modifier::LowerQ(nt) => num_text(
            nt,
            quarter,
            [
                &QUARTER_SHORT,
                &QUARTER_LONG,
                &QUARTER_NARROW,
                &QUARTER_NARROW,
            ],
        ),
        Modifier::LowerW(p) => pad(p, week_of_year(y, mo, d, FIRST_DAY, MIN_DAYS)),
        Modifier::UpperW(p) => pad(p, week_of_month(y, mo, d, FIRST_DAY)),
        Modifier::UpperE(t) => weekday_text(t).to_string(),
        Modifier::LowerE(nt) | Modifier::LowerC(nt) => match nt {
            NumText::Num(p) => pad(p, (wd() - FIRST_DAY + 7).rem_euclid(7) + 1),
            NumText::Text(t) => weekday_text(t).to_string(),
        },
        Modifier::UpperF(p) => pad(p, (d - 1).div_euclid(7) + 1),
        Modifier::LowerA(t) => {
            let names = match t {
                Text::Full => MARKER_LONG,
                Text::Narrow => MARKER_NARROW,
                Text::Short | Text::TwoLetterShort => MARKER_SHORT,
            };
            names[usize::from(f.hour >= 12)].to_string()
        }
        Modifier::LowerB(t) => {
            // `classifyDayPeriod`: am, pm, noon, midnight
            let i = if midnight {
                3
            } else if noon {
                2
            } else if f.hour < 12 {
                0
            } else {
                1
            };
            match t {
                Text::Full => DAY_PERIOD_LONG[i],
                Text::Narrow => DAY_PERIOD_NARROW[i],
                Text::Short | Text::TwoLetterShort => DAY_PERIOD_SHORT[i],
            }
            .to_string()
        }
        Modifier::UpperB(t) => {
            // `classifyExtendedDayPeriod`, `extendedDayPeriodIndex`
            let i = if midnight {
                0
            } else if noon {
                3
            } else if f.hour < 6 {
                1
            } else if f.hour < 12 {
                2
            } else if f.hour < 18 {
                4
            } else if f.hour < 21 {
                5
            } else {
                1
            };
            // enUS's long names are its short ones
            match t {
                Text::Narrow => EXT_PERIOD_NARROW[i],
                _ => EXT_PERIOD_SHORT[i],
            }
            .to_string()
        }
        // `Hour.Ordinal.toRelative`: 12 for 0 and 12
        Modifier::LowerH(p) => {
            let h = f.hour % 12;
            pad(p, if h == 0 { 12 } else { h })
        }
        Modifier::UpperK(p) => pad(p, f.hour % 12),
        // `shiftTo1BasedHour`: 24 for 0
        Modifier::LowerK(p) => pad(p, if f.hour == 0 { 24 } else { f.hour }),
        Modifier::UpperH(p) => pad(p, f.hour),
        Modifier::LowerM(p) => pad(p, f.minute),
        Modifier::LowerS(p) => pad(p, f.second),
        Modifier::UpperS(None) => pad(9, f.nano),
        Modifier::UpperS(Some(n)) => left_pad(9, &f.nano.to_string()).chars().take(n).collect(),
        Modifier::UpperA(p) => {
            let ms = (f.hour * 3600 + f.minute * 60 + f.second) * 1000 + f.nano / 1_000_000;
            pad(p, ms)
        }
        Modifier::LowerN(p) => pad(p, f.nano),
        Modifier::UpperN(p) => {
            let ns = (f.hour * 3600 + f.minute * 60 + f.second) * BILLION + f.nano;
            pad(p, ns)
        }
        Modifier::UpperV(0) => "unk".to_string(),
        Modifier::UpperV(_) | Modifier::LowerZ(true) | Modifier::LowerV(true) => {
            f.zone_text(&f.name)
        }
        Modifier::LowerZ(false) | Modifier::LowerV(false) => f.zone_text(&f.abbreviation),
        Modifier::UpperO(false) => {
            if f.offset == 0 {
                "GMT".to_string()
            } else {
<<<<<<< branch
                let (sign, t) = if f.offset >= 0 {
                    ("+", f.offset)
                } else {
                    ("-", -f.offset)
                };
                // `PlainTime.ofSeconds`
                let (h, m, s) = (t / 3600 % 24, t / 60 % 60, t % 60);
                let p2 = |v: i64| left_pad(2, &v.to_string());
                if s != 0 {
                    format!("GMT{sign}{h}:{}:{}", p2(m), p2(s))
                } else if m == 0 {
||||||| base
                let (sign, t) = if f.offset >= 0 {
                    ("+", f.offset)
                } else {
                    ("-", -f.offset)
                };
                let (h, m) = (t / 3600 % 24, t / 60 % 60);
                if m == 0 {
=======
                let (sign, (h, m, _)) = offset_time(&f.offset);
                if m == 0 {
>>>>>>> main
                    format!("GMT{sign}{h}")
                } else {
                    format!("GMT{sign}{h}:{}", p2(m))
                }
            }
        }
<<<<<<< branch
        Modifier::UpperO(true) | Modifier::UpperZ(OffsetZ::Full) => format_gmt_offset(f.offset),
        Modifier::UpperX(_) if f.offset == 0 => "Z".to_string(),
        Modifier::UpperX(x) | Modifier::LowerX(x) => format_offset_x(f.offset, x),
        Modifier::UpperZ(OffsetZ::HourMinute) => iso(f.offset, false),
||||||| base
        Modifier::UpperO(true) => {
            if f.offset == 0 {
                "GMT".to_string()
            } else {
                format!("GMT{}", to_iso_string(f.offset, 0, 1, true))
            }
        }
        Modifier::UpperX(x) | Modifier::LowerX(x) => {
            if matches!(m, Modifier::UpperX(_)) && f.offset == 0 {
                return "Z".to_string();
            }
            match x {
                OffsetX::Hour => to_iso_string(f.offset, 2, 1, false),
                OffsetX::HourMinute => to_iso_string(f.offset, 0, 1, false),
                OffsetX::HourMinuteColon => to_iso_string(f.offset, 0, 1, true),
                OffsetX::HourMinuteSecond => to_iso_string(f.offset, 0, 2, false),
                OffsetX::HourMinuteSecondColon => to_iso_string(f.offset, 0, 2, true),
            }
        }
        Modifier::UpperZ(OffsetZ::HourMinute) => to_iso_string(f.offset, 0, 2, false),
        Modifier::UpperZ(OffsetZ::Full) => {
            if f.offset == 0 {
                "GMT".to_string()
            } else {
                format!("GMT{}", to_iso_string(f.offset, 0, 1, true))
            }
        }
=======
        Modifier::UpperO(true) => {
            if f.offset == 0 {
                "GMT".to_string()
            } else {
                format!("GMT{}", to_iso_string(&f.offset, 0, 1, true))
            }
        }
        Modifier::UpperX(x) | Modifier::LowerX(x) => {
            if matches!(m, Modifier::UpperX(_)) && f.offset == 0 {
                return "Z".to_string();
            }
            match x {
                OffsetX::Hour => to_iso_string(&f.offset, 2, 1, false),
                OffsetX::HourMinute => to_iso_string(&f.offset, 0, 1, false),
                OffsetX::HourMinuteColon => to_iso_string(&f.offset, 0, 1, true),
                OffsetX::HourMinuteSecond => to_iso_string(&f.offset, 0, 2, false),
                OffsetX::HourMinuteSecondColon => to_iso_string(&f.offset, 0, 2, true),
            }
        }
        Modifier::UpperZ(OffsetZ::HourMinute) => to_iso_string(&f.offset, 0, 2, false),
        Modifier::UpperZ(OffsetZ::Full) => {
            if f.offset == 0 {
                "GMT".to_string()
            } else {
                format!("GMT{}", to_iso_string(&f.offset, 0, 1, true))
            }
        }
>>>>>>> main
        Modifier::UpperZ(OffsetZ::HourMinuteSecondColon) => {
            if f.offset == 0 {
                "Z".to_string()
            } else {
<<<<<<< branch
                iso(f.offset, true)
||||||| base
                to_iso_string(f.offset, 0, 2, true)
=======
                to_iso_string(&f.offset, 0, 2, true)
>>>>>>> main
            }
        }
    }
}

/// `GenericFormat.format` with `DateFormat.enUS` (an `.any` format: the date as it is).
fn format_parts(parts: &[Part], f: &Fields) -> String {
    parts
        .iter()
        .map(|p| match p {
            Part::Lit(s) => s.clone(),
            Part::Mod(m) => format_modifier(*m, f),
        })
        .collect()
}

/// `Std.Time.DateTime.format data format`: the date formatted by the format string, or
/// `error: <message>` when the string is no format.
#[lean_obj::lean_export("Std.Time.DateTime.format")]
pub fn date_time_format(data: DateTime, format: LString) -> LString {
    match spec_parse(format.as_str()) {
        Err(e) => LString::new(&format!("error: {e}")),
        Ok(parts) => LString::new(&format_parts(&parts, &Fields::of(&data))),
    }
}

/// `Std.Time.PlainDate.toLeanDateString input`: `uuuu-MM-dd` (`padFourDigitYear`: a `+` before a
/// year of more than four digits).
#[lean_obj::lean_export("Std.Time.PlainDate.toLeanDateString")]
pub fn to_lean_date_string(input: PlainDate) -> LString {
    LString::new(&format!(
        "{}-{}-{}",
<<<<<<< branch
        pad_four_digit_year(y.into()),
        pad(2, m.into()),
        pad(2, d.into())
||||||| base
        pad(4, y.into()),
        pad(2, m.into()),
        pad(2, d.into())
=======
        pad(4, Exact::of(input.year().as_obj())),
        pad(2, bounded(input.month())),
        pad(2, bounded(input.day()))
>>>>>>> main
    ))
}

// ----- Basic.lean's parsers, for the `MM-dd-uuuu` and `uuuu-MM-dd` formats

/// `exactlyChars (satisfy Char.isDigit) n` then `String.toNat!`, for the two and four digits of
/// these formats.
fn parse_num(s: &str, at: usize, n: usize) -> Result<(i64, usize), ParseError> {
    let mut pos = at;
    let mut v: i64 = 0;
    for _ in 0..n {
        match s[pos..].chars().next() {
            None => return err(pos, "unexpected end of input"),
            Some(c) if c.is_ascii_digit() => {
                v = v * 10 + i64::from(c as u8 - b'0');
                pos += 1;
            }
            Some(_) => return err(pos, "condition not satisfied"),
        }
    }
    Ok((v, pos))
}

/// `parseNatToBounded (parseFlexibleNum 2)` into `[lo, hi]`.
fn parse_bounded(s: &str, at: usize, lo: i64, hi: i64) -> Result<(i64, usize), ParseError> {
    let (v, pos) = parse_num(s, at, 2)?;
    if lo <= v && v <= hi {
        Ok((v, pos))
    } else {
        err(
            pos,
            format!("need a natural number in the interval of {lo} to {hi}"),
        )
    }
}

/// `parseFourDigitYear true (some 0)`: the year of `uuuu` where no numeric field follows it: four
/// digits, or after a sign (`+` or `-`) the whole run of digits, at least four.
fn parse_year(s: &str, at: usize) -> Result<(i64, usize), ParseError> {
    let (sign, at) = match s[at..].chars().next() {
        Some('+') => (Some(1), at + 1),
        Some('-') => (Some(-1), at + 1),
        _ => (None, at),
    };
    let width = match sign {
        Some(_) => s[at..]
            .bytes()
            .take_while(u8::is_ascii_digit)
            .count()
            .max(4),
        None => 4,
    };
<<<<<<< branch
    let (v, pos) = parse_num(s, at, width)?;
    Ok((sign.unwrap_or(1) * v as i64, pos))
||||||| base
    let (v, pos) = parse_num(s, at, 4)?;
    Ok((if neg { -(v as i64) } else { v as i64 }, pos))
=======
    let (v, pos) = parse_num(s, at, 4)?;
    Ok((if neg { -v } else { v }, pos))
>>>>>>> main
}

/// `skipString "-"` (`pstring`): `expected: -` without consuming when it is not there.
fn parse_dash(s: &str, at: usize) -> Result<usize, ParseError> {
    if s[at..].starts_with('-') {
        Ok(at + 1)
    } else {
        err(at, "expected: -")
    }
}

/// `PlainDate.ofYearMonthDay?`, then `eof`: the end of `builderParser`.
fn finish(s: &str, at: usize, y: i64, m: i64, d: i64) -> Result<(i64, i64, i64), ParseError> {
    if d > days_in_month(is_leap(&y.into()), m) {
        return err(at, "invalid date.");
    }
    if at < s.len() {
        return err(at, "expected end of input");
    }
    Ok((y, m, d))
}

/// `fromAmericanDateString`'s parser: `MM-dd-uuuu`.
fn parse_american(s: &str) -> Result<(i64, i64, i64), ParseError> {
    let (m, at) = parse_bounded(s, 0, 1, 12)?;
    let at = parse_dash(s, at)?;
    let (d, at) = parse_bounded(s, at, 1, 31)?;
    let at = parse_dash(s, at)?;
    let (y, at) = parse_year(s, at)?;
    finish(s, at, y, m, d)
}

/// `fromSQLDateString`'s parser: `uuuu-MM-dd`.
fn parse_sql(s: &str) -> Result<(i64, i64, i64), ParseError> {
    let (y, at) = parse_year(s, 0)?;
    let at = parse_dash(s, at)?;
    let (m, at) = parse_bounded(s, at, 1, 12)?;
    let at = parse_dash(s, at)?;
    let (d, at) = parse_bounded(s, at, 1, 31)?;
    finish(s, at, y, m, d)
}

/// `Std.Time.PlainDate.parse input`: `fromAmericanDateString input <|> fromSQLDateString input`,
/// the second's error when both fail.
#[lean_obj::lean_export("Std.Time.PlainDate.parse")]
pub fn plain_date_parse(input: LString) -> Except<LString, PlainDate> {
    let s = input.as_str();
    let r = parse_american(s).or_else(|_| parse_sql(s));
    match r {
        Ok((y, m, d)) => Except::ok(PlainDate::mk(
            Int::from_i64(y),
            Int::from_i64(m).into_obj(),
            Int::from_i64(d).into_obj(),
        )),
        Err(e) => Except::error(LString::new(&format!("offset {}: {}", e.at, e.msg))),
    }
}

/// `Std.Time.PlainDate.fromSQLDateString`'s builder (`fun y m d => PlainDate.ofYearMonthDay? y m
/// d`): the date when `d` fits `m` of `y`.
#[lean_obj::lean_export("Std.Time.PlainDate.fromSQLDateString._lam_0")]
pub fn from_sql_date_string_lam(year: Obj, month: Obj, day: Obj) -> Obj {
    if bounded(&day) <= days_in_month(is_leap(&Exact::of(&year)), bounded(&month)) {
        let date = PlainDate::mk(Int::from_obj(year), month, day);
        lean_types::Option::some(date).into_obj()
    } else {
        lean_types::Option::<PlainDate>::none().into_obj()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn fields(y: i64, m: i64, d: i64, h: i64, mi: i64, s: i64, ns: i64, off: i64) -> Fields {
        Fields {
            y: y.into(),
            m,
            d,
            hour: h,
            minute: mi,
            second: s,
            nano: ns,
            offset: off.into(),
            name: "America/Los_Angeles".into(),
            abbreviation: "PST".into(),
        }
    }

    fn fmt(spec: &str, f: &Fields) -> String {
        match spec_parse(spec) {
            Ok(p) => format_parts(&p, f),
            Err(e) => format!("error: {e}"),
        }
    }

    /// spec 002 FR29: the date arithmetic of PlainDate.lean: 1970-01-01 was a Thursday, 2024-12-31 a Tuesday in
    /// week 1 of 2025 for US weeks (Sunday first, one day enough).
    #[test]
    fn weeks_and_weekdays_follow_plain_date() {
        let y = |v: i64| Exact::from(v);
        assert_eq!(to_epoch_day(&y(1970), 1, 1), y(0));
        assert_eq!(weekday(&y(1970), 1, 1), 4);
        assert_eq!(weekday(&y(1969), 12, 28), 7);
        assert_eq!(weekday(&y(2024), 12, 31), 2);
        assert_eq!(week_of_year(&y(2024), 12, 31, 7, 1), 1);
        assert_eq!(week_year(&y(2024), 12, 31, 7, 1), y(2025));
        assert_eq!(week_of_year(&y(2026), 12, 14, 7, 1), 51);
        assert_eq!(day_of_year(&y(2024), 12, 31), 366);
        assert_eq!(week_of_month(&y(2026), 12, 14, 7), 3);
    }

    /// spec 002 FR29: formats as Format/Basic.lean writes them.
    #[test]
    fn formats_render_as_lean_renders_them() {
        let f = fields(2026, 12, 14, 15, 4, 5, 123_456_789, -8 * 3600);
        assert_eq!(
            fmt("uuuu-MM-dd'T'HH:mm:ss.SSSXXX", &f),
            "2026-12-14T15:04:05.123-08:00"
        );
        assert_eq!(
            fmt("EEEE, MMMM d, uuuu hh:mm a", &f),
            "Monday, December 14, 2026 03:04 PM"
        );
        assert_eq!(
            fmt("EEE MMM d HH:mm:ss uuuu", &f),
            "Mon Dec 14 15:04:05 2026"
        );
        assert_eq!(
            fmt("Z ZZZZ ZZZZZ O OOOO x X", &f),
            "-0800 GMT-08:00 -08:00 GMT-8 GMT-08:00 -08 -08"
        );
        assert_eq!(
            fmt("z zzzz VV V", &f),
            "PST America/Los_Angeles America/Los_Angeles unk"
        );
        assert_eq!(
            fmt("D w W e c F Q QQQ QQQQ G GGGG", &f),
            "348 51 3 2 2 2 4 Q4 4th quarter AD Anno Domini"
        );
        assert_eq!(fmt("B b", &f), "in the afternoon PM");
        assert_eq!(fmt("SSSSSSSSS n", &f), "123456789 123456789");
        let utc = fields(-44, 3, 15, 0, 0, 0, 0, 0);
        assert_eq!(fmt("y G u X", &utc), "45 BC -44 Z");
        assert_eq!(fmt("k K h b", &utc), "24 0 12 midnight");
    }

    /// spec 036 FR5: Lean v4.37's formatter: a `+` before a four-letter year of more than four
    /// digits, the week-based year as it is, the long AM/PM markers, and the offsets' seconds
    /// (`Offset.toIsoString`, `formatOffsetX`'s dropped seconds, `O`'s `h:mm:ss`).
    #[test]
    fn formats_render_as_lean_v4_37_renders_them() {
        let far = fields(12345, 6, 15, 13, 0, 0, 0, 0);
        assert_eq!(fmt("uuuu yyyy YYYY uu", &far), "+12345 +12345 +12345 45");
        assert_eq!(fmt("aaaa a aaaaa", &far), "post meridiem PM p");
        let zero = fields(0, 6, 15, 0, 0, 0, 0, 0);
        assert_eq!(fmt("Y YYYY y G", &zero), "0 0000 1 BC");
        let mut odd = fields(2026, 12, 14, 9, 0, 0, 0, 5400 + 15);
        assert_eq!(
            fmt("O OOOO x xx xxx xxxx xxxxx X Z ZZZZ ZZZZZ", &odd),
            "GMT+1:30:15 GMT+01:30:15 +0130 +0130 +01:30 +013015 +01:30:15 +0130 +013015 \
             GMT+01:30:15 +01:30:15"
        );
        odd.offset = -(3600 + 15);
        assert_eq!(fmt("x X xxxxx O", &odd), "-01 -01 -01:00:15 GMT-1:00:15");
        odd.name = "+01:00:15".into();
        assert_eq!(fmt("VV zzzz", &odd), "GMT-01:00:15 GMT-01:00:15");
    }

    /// spec 002 FR29: format strings that are no formats: `offset N: …`, as `specParser.run`
    /// reports them.
    #[test]
    fn bad_formats_report_lean_errors() {
        let f = fields(2026, 12, 14, 0, 0, 0, 0, 0);
        assert_eq!(
            fmt("dddd", &f),
            "error: offset 4: invalid quantity of characters for 'd'"
        );
        assert_eq!(
            fmt("VVV", &f),
            "error: offset 3: invalid quantity of characters for 'V': must be 1 or 2"
        );
        assert_eq!(fmt("j", &f), "error: offset 0: expected end of input");
        assert_eq!(fmt("'abc", &f), "error: offset 4: unexpected end of input");
        assert_eq!(fmt("''", &f), "error: offset 1: condition not satisfied");
        assert_eq!(fmt("\\", &f), "error: offset 1: unexpected end of input");
        assert_eq!(fmt("'q'\\x--", &f), "qx--");
    }

    /// spec 002 FR29: `PlainDate.parse`: either format; the SQL parser's error when neither
    /// parses.
    #[test]
    fn dates_parse_in_either_format() {
        assert_eq!(parse_american("12-14-2026").ok(), Some((2026, 12, 14)));
        assert_eq!(parse_sql("2026-12-14").ok(), Some((2026, 12, 14)));
        assert_eq!(parse_sql("-0044-03-15").ok(), Some((-44, 3, 15)));
        let e = parse_sql("2026-02-30").err().map(|e| (e.at, e.msg));
        assert_eq!(e, Some((10, "invalid date.".to_string())));
        let e = parse_sql("2026-13-01").err().map(|e| (e.at, e.msg));
        assert_eq!(
            e,
            Some((
                7,
                "need a natural number in the interval of 1 to 12".to_string()
            ))
        );
        let e = parse_sql("2026-12-1").err().map(|e| (e.at, e.msg));
        assert_eq!(e, Some((9, "unexpected end of input".to_string())));
        let e = parse_sql("2026-12-14x").err().map(|e| (e.at, e.msg));
        assert_eq!(e, Some((10, "expected end of input".to_string())));
    }
}

// ----- Format.lean's fixed formats (`Formats.*`): `GenericFormat.format`, or `formatBuilder`
// given the values the Lean source passes

/// The `Fields` of a civil date-time (`formatBuilder`'s values; the formats below read no zone).
fn plain_fields(date: Option<&PlainDate>, time: &PlainTime) -> Fields {
    Fields {
        y: date.map_or(0.into(), |d| Exact::of(d.year().as_obj())),
        m: date.map_or(0, |d| bounded(d.month())),
        d: date.map_or(0, |d| bounded(d.day())),
        hour: bounded(time.hour()),
        minute: bounded(time.minute()),
        second: bounded(time.second()),
        nano: bounded(time.nanosecond()),
        offset: 0.into(),
        name: String::new(),
        abbreviation: String::new(),
    }
}

/// A format the Lean source spells (`datespec("…")`), applied to `f`.
fn format_spec(spec: &str, f: &Fields) -> String {
    format_parts(&spec_parse(spec).expect("a valid format"), f)
}

/// `Std.Time.DateTime.toISO8601String date`: `Formats.iso8601.format date`
/// (`uuuu-MM-dd'T'HH:mm:ssXXX`).
#[lean_obj::lean_export("Std.Time.DateTime.toISO8601String")]
pub fn to_iso8601_string(date: DateTime) -> LString {
    LString::new(&format_spec("uuuu-MM-dd'T'HH:mm:ssXXX", &Fields::of(&date)))
}

/// `Std.Time.PlainTime.toLeanTime24Hour input`: `HH:mm:ss.SSSSSSSSS`
/// (`Formats.leanTime24Hour.formatBuilder` of the hour, minute, second and nanosecond).
#[lean_obj::lean_export("Std.Time.PlainTime.toLeanTime24Hour")]
pub fn to_lean_time24_hour(input: PlainTime) -> LString {
    LString::new(&format_spec(
        "HH:mm:ss.SSSSSSSSS",
        &plain_fields(None, &input),
    ))
}

/// `Std.Time.PlainDateTime.toLeanDateTimeString pdt`: `uuuu-MM-dd'T'HH:mm:ss.SSSSSSSSS`
/// (`Formats.leanDateTime24Hour.formatBuilder`).
#[lean_obj::lean_export("Std.Time.PlainDateTime.toLeanDateTimeString")]
pub fn to_lean_date_time_string(pdt: PlainDateTime) -> LString {
    let f = plain_fields(Some(pdt.date()), pdt.time());
    LString::new(&format_spec("uuuu-MM-dd'T'HH:mm:ss.SSSSSSSSS", &f))
}

/// `Std.Time.DateTime.toLeanDateTimeWithIdentifierString zdt`:
/// `uuuu-MM-dd'T'HH:mm:ss.SSSSSSSSS'['zzzz']'` (`formatBuilder` given the zone's name, which it
/// prints as it is).
#[lean_obj::lean_export("Std.Time.DateTime.toLeanDateTimeWithIdentifierString")]
pub fn to_lean_date_time_with_identifier_string(zdt: DateTime) -> LString {
    let f = Fields::of(&zdt);
    LString::new(&format!(
        "{}[{}]",
        format_spec("uuuu-MM-dd'T'HH:mm:ss.SSSSSSSSS", &f),
        zdt.timezone().name().as_str()
    ))
}

/// `Std.Time.DateTime.toLeanDateTimeWithZoneString zdt`: `Formats.leanDateTimeWithZone`
/// (`uuuu-MM-dd'T'HH:mm:ss.SSSSSSSSSZZZZZ`) of its fields (Format.lean; IR, Dec 15: for
/// `instance : Repr DateTime`).
#[lean_obj::lean_export("Std.Time.DateTime.toLeanDateTimeWithZoneString")]
pub fn to_lean_date_time_with_zone_string(zdt: DateTime) -> LString {
    let f = Fields::of(&zdt);
    LString::new(&format_spec("uuuu-MM-dd'T'HH:mm:ss.SSSSSSSSSZZZZZ", &f))
}

/// `Std.Time.DateTime.fromISO8601String input`: `Formats.iso8601.parse input`.
#[lean_obj::lean_export("Std.Time.DateTime.fromISO8601String")]
pub fn from_iso8601_string(input: LString) -> Except<LString, DateTime> {
    let format = crate::system::lean_std::time::format::lean_consts::c_l_std_time_formats_iso8601();
    match super::parse::iso8601_parse(&format, input.as_str()) {
        Ok(date) => Except::ok(date),
        Err(e) => Except::error(LString::new(&e)),
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj, s};
    lean_obj::import! {
        pap fn p_l_std_time_datetime_instrepr_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_DateTime_instRepr___lam__0___boxed" / 2;
        pap fn p_l_std_time_datetime_toleandatetimewithidentifierstring_0() -> lean_obj::closure::Closure = "l_Std_Time_DateTime_toLeanDateTimeWithIdentifierString" / 1;
        pap fn p_l_std_time_plaindate_instrepr_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_PlainDate_instRepr___lam__0___boxed" / 2;
        pap fn p_l_std_time_plaindate_toleandatestring_0() -> lean_obj::closure::Closure = "l_Std_Time_PlainDate_toLeanDateString" / 1;
        pap fn p_l_std_time_plaindatetime_instrepr_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_PlainDateTime_instRepr___lam__0___boxed" / 2;
        pap fn p_l_std_time_plaindatetime_toleandatetimestring_0() -> lean_obj::closure::Closure = "l_Std_Time_PlainDateTime_toLeanDateTimeString" / 1;
        pap fn p_l_std_time_plaintime_instrepr_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_PlainTime_instRepr___lam__0___boxed" / 2;
        pap fn p_l_std_time_plaintime_toleantime24hour_0() -> lean_obj::closure::Closure = "l_Std_Time_PlainTime_toLeanTime24Hour" / 1;
    }
    lean_obj::global! {
        pub static G_L_STD_TIME_DATEFORMAT_ENUS: lean_obj::Obj = "l_Std_Time_DateFormat_enUS";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Std.Time.Format.0.Std.Time.Formats.httpDateAscTime", module = "Std.Time.Format")] pub c_l_private_std_time_format_0_std_time_formats_httpdateasctime "_private.Std.Time.Format.0.Std.Time.Formats.httpDateAscTime" = {
        let v5497_x_1 = c_l_std_time_formats_asctime_closed_15();
        let v5497_x_2 = c_l_std_time_formats_rfc822_closed_1();
        let v5498_x_1 = ctor(1, [v5497_x_2.clone(), v5497_x_1.clone()], 0).finish();
        let v5498_x_2 = c_l_std_time_formats_iso8601_closed_0();
        ctor(0, [v5498_x_2.clone(), v5498_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Std.Time.Format.0.Std.Time.Formats.httpDateAscTimePadded", module = "Std.Time.Format")] pub c_l_private_std_time_format_0_std_time_formats_httpdateasctimepadded "_private.Std.Time.Format.0.Std.Time.Formats.httpDateAscTimePadded" = {
        let v5501_x_1 = c_l_std_time_formats_asctime_closed_12();
        let v5500_x_1 = s("  ");
        let v5501_x_2 = ctor(0, [v5500_x_1.clone()], 0).finish();
        let v5502_x_1 = ctor(1, [v5501_x_2.clone(), v5501_x_1.clone()], 0).finish();
        let v5502_x_2 = c_l_std_time_formats_asctime_closed_4();
        let v5503_x_1 = ctor(1, [v5502_x_2.clone(), v5502_x_1.clone()], 0).finish();
        let v5503_x_2 = c_l_std_time_formats_time12hour_closed_3();
        let v5504_x_1 = ctor(1, [v5503_x_2.clone(), v5503_x_1.clone()], 0).finish();
        let v5504_x_2 = c_l_std_time_formats_rfc822_closed_1();
        let v5505_x_1 = ctor(1, [v5504_x_2.clone(), v5504_x_1.clone()], 0).finish();
        let v5505_x_2 = c_l_std_time_formats_iso8601_closed_0();
        ctor(0, [v5505_x_2.clone(), v5505_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Std.Time.Format.0.Std.Time.Formats.httpDateRFC850", module = "Std.Time.Format")] pub c_l_private_std_time_format_0_std_time_formats_httpdaterfc850 "_private.Std.Time.Format.0.Std.Time.Formats.httpDateRFC850" = {
        let v5512_x_1 = c_l_std_time_formats_httpdate_closed_9();
        let v5510_x_1 = boxed(1);
        let v5511_x_1 = ctor(1, [v5510_x_1.clone()], 0).finish();
        let v5512_x_2 = ctor(1, [v5511_x_1.clone()], 0).finish();
        let v5513_x_1 = ctor(1, [v5512_x_2.clone(), v5512_x_1.clone()], 0).finish();
        let v5513_x_2 = c_l_std_time_formats_iso8601_closed_4();
        let v5514_x_1 = ctor(1, [v5513_x_2.clone(), v5513_x_1.clone()], 0).finish();
        let v5514_x_2 = c_l_std_time_formats_asctime_closed_4();
        let v5515_x_1 = ctor(1, [v5514_x_2.clone(), v5514_x_1.clone()], 0).finish();
        let v5515_x_2 = c_l_std_time_formats_iso8601_closed_4();
        let v5516_x_1 = ctor(1, [v5515_x_2.clone(), v5515_x_1.clone()], 0).finish();
        let v5516_x_2 = c_l_std_time_formats_iso8601_closed_9();
        let v5517_x_1 = ctor(1, [v5516_x_2.clone(), v5516_x_1.clone()], 0).finish();
        let v5517_x_2 = c_l_std_time_formats_longdateformat_closed_3();
        let v5508_x_1 = ctor(1, [v5517_x_2.clone(), v5517_x_1.clone()], 0).finish();
        let v5506_x_1 = c_l_std_time_formats_longdateformat_closed_4();
        let v5507_x_1 = ctor(13, [v5506_x_1.clone()], 0).finish();
        let v5508_x_2 = ctor(1, [v5507_x_1.clone()], 0).finish();
        let v5509_x_1 = ctor(1, [v5508_x_2.clone(), v5508_x_1.clone()], 0).finish();
        let v5509_x_2 = c_l_std_time_formats_iso8601_closed_0();
        ctor(0, [v5509_x_2.clone(), v5509_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.DateTime.instRepr", module = "Std.Time.Format")] pub c_l_std_time_datetime_instrepr "Std.Time.DateTime.instRepr" = { obj(p_l_std_time_datetime_instrepr_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.DateTime.instToString", module = "Std.Time.Format")] pub c_l_std_time_datetime_insttostring "Std.Time.DateTime.instToString" = { obj(p_l_std_time_datetime_toleandatetimewithidentifierstring_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Formats.americanDate", module = "Std.Time.Format")] pub c_l_std_time_formats_americandate "Std.Time.Formats.americanDate" = {
        let v7185_x_1 = c_l_std_time_formats_americandate_closed_1();
        let v7185_x_2 = c_l_std_time_formats_iso8601_closed_9();
        let v7186_x_1 = ctor(1, [v7185_x_2.clone(), v7185_x_1.clone()], 0).finish();
        let v7186_x_2 = c_l_std_time_formats_iso8601_closed_4();
        let v7187_x_1 = ctor(1, [v7186_x_2.clone(), v7186_x_1.clone()], 0).finish();
        let v7187_x_2 = c_l_std_time_formats_iso8601_closed_7();
        let v7188_x_1 = ctor(1, [v7187_x_2.clone(), v7187_x_1.clone()], 0).finish();
        let v7188_x_2 = c_l_std_time_formats_iso8601_closed_0();
        ctor(0, [v7188_x_2.clone(), v7188_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_formats_americandate_closed_0 "Std.Time.Formats.americanDate._closed_0" = {
        let x_1 = boxed(0);
        let x_2 = c_l_std_time_formats_iso8601_closed_2();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_formats_americandate_closed_1 "Std.Time.Formats.americanDate._closed_1" = {
        let x_1 = c_l_std_time_formats_americandate_closed_0();
        let x_2 = c_l_std_time_formats_iso8601_closed_4();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Formats.ascTime", module = "Std.Time.Format")] pub c_l_std_time_formats_asctime "Std.Time.Formats.ascTime" = {
        let v7195_x_1 = c_l_std_time_formats_asctime_closed_15();
        let v7189_x_1 = 0u8;
        let v7190_x_1 = ctor(12, [], 1).u8(0, v7189_x_1).finish();
        let v7195_x_2 = ctor(1, [v7190_x_1.clone()], 0).finish();
        let v7196_x_1 = ctor(1, [v7195_x_2.clone(), v7195_x_1.clone()], 0).finish();
        let v7196_x_2 = c_l_std_time_formats_iso8601_closed_0();
        ctor(0, [v7196_x_2.clone(), v7196_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_formats_asctime_closed_12 "Std.Time.Formats.ascTime._closed_12" = {
        let v7198_x_1 = c_l_std_time_formats_americandate_closed_0();
        let v7198_x_2 = c_l_std_time_formats_time12hour_closed_3();
        let v7199_x_1 = ctor(1, [v7198_x_2.clone(), v7198_x_1.clone()], 0).finish();
        let v7199_x_2 = c_l_std_time_formats_iso8601_closed_19();
        let v7200_x_1 = ctor(1, [v7199_x_2.clone(), v7199_x_1.clone()], 0).finish();
        let v7200_x_2 = c_l_std_time_formats_iso8601_closed_15();
        let v7201_x_1 = ctor(1, [v7200_x_2.clone(), v7200_x_1.clone()], 0).finish();
        let v7201_x_2 = c_l_std_time_formats_iso8601_closed_17();
        let v7202_x_1 = ctor(1, [v7201_x_2.clone(), v7201_x_1.clone()], 0).finish();
        let v7202_x_2 = c_l_std_time_formats_iso8601_closed_15();
        let v7191_x_1 = ctor(1, [v7202_x_2.clone(), v7202_x_1.clone()], 0).finish();
        let v7191_x_2 = c_l_std_time_formats_iso8601_closed_13();
        let v7192_x_1 = ctor(1, [v7191_x_2.clone(), v7191_x_1.clone()], 0).finish();
        let v7192_x_2 = c_l_std_time_formats_time12hour_closed_3();
        let x_1 = ctor(1, [v7192_x_2.clone(), v7192_x_1.clone()], 0).finish();
        let x_2 = c_l_std_time_formats_longdateformat_closed_8();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_formats_asctime_closed_15 "Std.Time.Formats.ascTime._closed_15" = {
        let v7193_x_1 = c_l_std_time_formats_asctime_closed_12();
        let v7193_x_2 = c_l_std_time_formats_time12hour_closed_3();
        let v7194_x_1 = ctor(1, [v7193_x_2.clone(), v7193_x_1.clone()], 0).finish();
        let v7194_x_2 = c_l_std_time_formats_asctime_closed_4();
        let x_1 = ctor(1, [v7194_x_2.clone(), v7194_x_1.clone()], 0).finish();
        let x_2 = c_l_std_time_formats_time12hour_closed_3();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_formats_asctime_closed_2 "Std.Time.Formats.ascTime._closed_2" = { let x_1 = 0u8; let x_2 = boxed(x_1 as usize); ctor(1, [x_2.clone()], 0).finish() } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_formats_asctime_closed_4 "Std.Time.Formats.ascTime._closed_4" = {
        let v7197_x_1 = c_l_std_time_formats_asctime_closed_2();
        let x_1 = ctor(4, [v7197_x_1.clone()], 0).finish();
        ctor(1, [x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Formats.dateTime24Hour", module = "Std.Time.Format")] pub c_l_std_time_formats_datetime24hour "Std.Time.Formats.dateTime24Hour" = {
        let v7204_x_1 = c_l_std_time_formats_datetime24hour_closed_10();
        let v7204_x_2 = c_l_std_time_formats_iso8601_closed_15();
        let v7205_x_1 = ctor(1, [v7204_x_2.clone(), v7204_x_1.clone()], 0).finish();
        let v7205_x_2 = c_l_std_time_formats_iso8601_closed_9();
        let v7206_x_1 = ctor(1, [v7205_x_2.clone(), v7205_x_1.clone()], 0).finish();
        let v7206_x_2 = c_l_std_time_formats_iso8601_closed_4();
        let v7207_x_1 = ctor(1, [v7206_x_2.clone(), v7206_x_1.clone()], 0).finish();
        let v7207_x_2 = c_l_std_time_formats_iso8601_closed_7();
        let v7208_x_1 = ctor(1, [v7207_x_2.clone(), v7207_x_1.clone()], 0).finish();
        let v7208_x_2 = c_l_std_time_formats_iso8601_closed_4();
        let v7209_x_1 = ctor(1, [v7208_x_2.clone(), v7208_x_1.clone()], 0).finish();
        let v7209_x_2 = c_l_std_time_formats_iso8601_closed_2();
        let v7210_x_1 = ctor(1, [v7209_x_2.clone(), v7209_x_1.clone()], 0).finish();
        let v7210_x_2 = c_l_std_time_formats_iso8601_closed_0();
        ctor(0, [v7210_x_2.clone(), v7210_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_formats_datetime24hour_closed_1 "Std.Time.Formats.dateTime24Hour._closed_1" = { let x_1 = s("."); ctor(0, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_formats_datetime24hour_closed_10 "Std.Time.Formats.dateTime24Hour._closed_10" = {
        let v7212_x_1 = boxed(0);
        let v7212_x_2 = c_l_std_time_formats_datetime24hour_closed_3();
        let v7213_x_1 = ctor(1, [v7212_x_2.clone(), v7212_x_1.clone()], 0).finish();
        let v7213_x_2 = c_l_std_time_formats_datetime24hour_closed_1();
        let v7214_x_1 = ctor(1, [v7213_x_2.clone(), v7213_x_1.clone()], 0).finish();
        let v7214_x_2 = c_l_std_time_formats_iso8601_closed_19();
        let v7215_x_1 = ctor(1, [v7214_x_2.clone(), v7214_x_1.clone()], 0).finish();
        let v7215_x_2 = c_l_std_time_formats_iso8601_closed_15();
        let v7216_x_1 = ctor(1, [v7215_x_2.clone(), v7215_x_1.clone()], 0).finish();
        let v7216_x_2 = c_l_std_time_formats_iso8601_closed_17();
        let v7217_x_1 = ctor(1, [v7216_x_2.clone(), v7216_x_1.clone()], 0).finish();
        let v7217_x_2 = c_l_std_time_formats_iso8601_closed_15();
        let x_1 = ctor(1, [v7217_x_2.clone(), v7217_x_1.clone()], 0).finish();
        let x_2 = c_l_std_time_formats_iso8601_closed_13();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_formats_datetime24hour_closed_3 "Std.Time.Formats.dateTime24Hour._closed_3" = {
        let v7211_x_1 = boxed(0);
        let x_1 = ctor(25, [v7211_x_1.clone()], 0).finish();
        ctor(1, [x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Formats.dateTimeWithZone", module = "Std.Time.Format")] pub c_l_std_time_formats_datetimewithzone "Std.Time.Formats.dateTimeWithZone" = {
        let v7227_x_1 = c_l_std_time_formats_datetimewithzone_closed_2();
        let v7227_x_2 = c_l_std_time_formats_datetime24hour_closed_3();
        let v7228_x_1 = ctor(1, [v7227_x_2.clone(), v7227_x_1.clone()], 0).finish();
        let v7228_x_2 = c_l_std_time_formats_datetime24hour_closed_1();
        let v7229_x_1 = ctor(1, [v7228_x_2.clone(), v7228_x_1.clone()], 0).finish();
        let v7229_x_2 = c_l_std_time_formats_iso8601_closed_19();
        let v7230_x_1 = ctor(1, [v7229_x_2.clone(), v7229_x_1.clone()], 0).finish();
        let v7230_x_2 = c_l_std_time_formats_iso8601_closed_15();
        let v7231_x_1 = ctor(1, [v7230_x_2.clone(), v7230_x_1.clone()], 0).finish();
        let v7231_x_2 = c_l_std_time_formats_iso8601_closed_17();
        let v7232_x_1 = ctor(1, [v7231_x_2.clone(), v7231_x_1.clone()], 0).finish();
        let v7232_x_2 = c_l_std_time_formats_iso8601_closed_15();
        let v7233_x_1 = ctor(1, [v7232_x_2.clone(), v7232_x_1.clone()], 0).finish();
        let v7233_x_2 = c_l_std_time_formats_iso8601_closed_13();
        let v7220_x_1 = ctor(1, [v7233_x_2.clone(), v7233_x_1.clone()], 0).finish();
        let v7220_x_2 = c_l_std_time_formats_iso8601_closed_11();
        let v7221_x_1 = ctor(1, [v7220_x_2.clone(), v7220_x_1.clone()], 0).finish();
        let v7221_x_2 = c_l_std_time_formats_iso8601_closed_9();
        let v7222_x_1 = ctor(1, [v7221_x_2.clone(), v7221_x_1.clone()], 0).finish();
        let v7222_x_2 = c_l_std_time_formats_iso8601_closed_4();
        let v7223_x_1 = ctor(1, [v7222_x_2.clone(), v7222_x_1.clone()], 0).finish();
        let v7223_x_2 = c_l_std_time_formats_iso8601_closed_7();
        let v7224_x_1 = ctor(1, [v7223_x_2.clone(), v7223_x_1.clone()], 0).finish();
        let v7224_x_2 = c_l_std_time_formats_iso8601_closed_4();
        let v7225_x_1 = ctor(1, [v7224_x_2.clone(), v7224_x_1.clone()], 0).finish();
        let v7225_x_2 = c_l_std_time_formats_iso8601_closed_2();
        let v7226_x_1 = ctor(1, [v7225_x_2.clone(), v7225_x_1.clone()], 0).finish();
        let v7226_x_2 = c_l_std_time_formats_iso8601_closed_0();
        ctor(0, [v7226_x_2.clone(), v7226_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_formats_datetimewithzone_closed_2 "Std.Time.Formats.dateTimeWithZone._closed_2" = {
        let x_1 = boxed(0);
        let v7218_x_1 = 0u8;
        let v7219_x_1 = ctor(35, [], 1).u8(0, v7218_x_1).finish();
        let x_2 = ctor(1, [v7219_x_1.clone()], 0).finish();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Formats.europeanDate", module = "Std.Time.Format")] pub c_l_std_time_formats_europeandate "Std.Time.Formats.europeanDate" = {
        let v7234_x_1 = c_l_std_time_formats_americandate_closed_1();
        let v7234_x_2 = c_l_std_time_formats_iso8601_closed_7();
        let v7235_x_1 = ctor(1, [v7234_x_2.clone(), v7234_x_1.clone()], 0).finish();
        let v7235_x_2 = c_l_std_time_formats_iso8601_closed_4();
        let v7236_x_1 = ctor(1, [v7235_x_2.clone(), v7235_x_1.clone()], 0).finish();
        let v7236_x_2 = c_l_std_time_formats_iso8601_closed_9();
        let v7237_x_1 = ctor(1, [v7236_x_2.clone(), v7236_x_1.clone()], 0).finish();
        let v7237_x_2 = c_l_std_time_formats_iso8601_closed_0();
        ctor(0, [v7237_x_2.clone(), v7237_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Formats.httpDate", module = "Std.Time.Format")] pub c_l_std_time_formats_httpdate "Std.Time.Formats.httpDate" = {
        let v7240_x_1 = c_l_std_time_formats_httpdate_closed_9();
        let v7240_x_2 = c_l_std_time_formats_iso8601_closed_2();
        let v7241_x_1 = ctor(1, [v7240_x_2.clone(), v7240_x_1.clone()], 0).finish();
        let v7241_x_2 = c_l_std_time_formats_time12hour_closed_3();
        let v7242_x_1 = ctor(1, [v7241_x_2.clone(), v7241_x_1.clone()], 0).finish();
        let v7242_x_2 = c_l_std_time_formats_asctime_closed_4();
        let v7243_x_1 = ctor(1, [v7242_x_2.clone(), v7242_x_1.clone()], 0).finish();
        let v7243_x_2 = c_l_std_time_formats_time12hour_closed_3();
        let v7244_x_1 = ctor(1, [v7243_x_2.clone(), v7243_x_1.clone()], 0).finish();
        let v7244_x_2 = c_l_std_time_formats_iso8601_closed_9();
        let v7245_x_1 = ctor(1, [v7244_x_2.clone(), v7244_x_1.clone()], 0).finish();
        let v7245_x_2 = c_l_std_time_formats_longdateformat_closed_3();
        let v7246_x_1 = ctor(1, [v7245_x_2.clone(), v7245_x_1.clone()], 0).finish();
        let v7246_x_2 = c_l_std_time_formats_rfc822_closed_1();
        let v7247_x_1 = ctor(1, [v7246_x_2.clone(), v7246_x_1.clone()], 0).finish();
        let v7247_x_2 = c_l_std_time_formats_iso8601_closed_0();
        ctor(0, [v7247_x_2.clone(), v7247_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_formats_httpdate_closed_9 "Std.Time.Formats.httpDate._closed_9" = {
        let v7248_x_1 = boxed(0);
        let v7239_x_1 = s("GMT");
        let v7248_x_2 = ctor(0, [v7239_x_1.clone()], 0).finish();
        let v7249_x_1 = ctor(1, [v7248_x_2.clone(), v7248_x_1.clone()], 0).finish();
        let v7249_x_2 = c_l_std_time_formats_time12hour_closed_3();
        let v7250_x_1 = ctor(1, [v7249_x_2.clone(), v7249_x_1.clone()], 0).finish();
        let v7250_x_2 = c_l_std_time_formats_iso8601_closed_19();
        let v7251_x_1 = ctor(1, [v7250_x_2.clone(), v7250_x_1.clone()], 0).finish();
        let v7251_x_2 = c_l_std_time_formats_iso8601_closed_15();
        let v7252_x_1 = ctor(1, [v7251_x_2.clone(), v7251_x_1.clone()], 0).finish();
        let v7252_x_2 = c_l_std_time_formats_iso8601_closed_17();
        let v7253_x_1 = ctor(1, [v7252_x_2.clone(), v7252_x_1.clone()], 0).finish();
        let v7253_x_2 = c_l_std_time_formats_iso8601_closed_15();
        let v7254_x_1 = ctor(1, [v7253_x_2.clone(), v7253_x_1.clone()], 0).finish();
        let v7254_x_2 = c_l_std_time_formats_iso8601_closed_13();
        let x_1 = ctor(1, [v7254_x_2.clone(), v7254_x_1.clone()], 0).finish();
        let x_2 = c_l_std_time_formats_time12hour_closed_3();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Formats.iso8601", module = "Std.Time.Format")] pub c_l_std_time_formats_iso8601 "Std.Time.Formats.iso8601" = {
        let v7263_x_1 = boxed(0);
        let v7261_x_1 = 2u8;
        let v7262_x_1 = ctor(33, [], 1).u8(0, v7261_x_1).finish();
        let v7263_x_2 = ctor(1, [v7262_x_1.clone()], 0).finish();
        let v7264_x_1 = ctor(1, [v7263_x_2.clone(), v7263_x_1.clone()], 0).finish();
        let v7264_x_2 = c_l_std_time_formats_iso8601_closed_19();
        let v7265_x_1 = ctor(1, [v7264_x_2.clone(), v7264_x_1.clone()], 0).finish();
        let v7265_x_2 = c_l_std_time_formats_iso8601_closed_15();
        let v7266_x_1 = ctor(1, [v7265_x_2.clone(), v7265_x_1.clone()], 0).finish();
        let v7266_x_2 = c_l_std_time_formats_iso8601_closed_17();
        let v7267_x_1 = ctor(1, [v7266_x_2.clone(), v7266_x_1.clone()], 0).finish();
        let v7267_x_2 = c_l_std_time_formats_iso8601_closed_15();
        let v7268_x_1 = ctor(1, [v7267_x_2.clone(), v7267_x_1.clone()], 0).finish();
        let v7268_x_2 = c_l_std_time_formats_iso8601_closed_13();
        let v7269_x_1 = ctor(1, [v7268_x_2.clone(), v7268_x_1.clone()], 0).finish();
        let v7269_x_2 = c_l_std_time_formats_iso8601_closed_11();
        let v7270_x_1 = ctor(1, [v7269_x_2.clone(), v7269_x_1.clone()], 0).finish();
        let v7270_x_2 = c_l_std_time_formats_iso8601_closed_9();
        let v7272_x_1 = ctor(1, [v7270_x_2.clone(), v7270_x_1.clone()], 0).finish();
        let v7272_x_2 = c_l_std_time_formats_iso8601_closed_4();
        let v7273_x_1 = ctor(1, [v7272_x_2.clone(), v7272_x_1.clone()], 0).finish();
        let v7273_x_2 = c_l_std_time_formats_iso8601_closed_7();
        let v7274_x_1 = ctor(1, [v7273_x_2.clone(), v7273_x_1.clone()], 0).finish();
        let v7274_x_2 = c_l_std_time_formats_iso8601_closed_4();
        let v7275_x_1 = ctor(1, [v7274_x_2.clone(), v7274_x_1.clone()], 0).finish();
        let v7275_x_2 = c_l_std_time_formats_iso8601_closed_2();
        let v7276_x_1 = ctor(1, [v7275_x_2.clone(), v7275_x_1.clone()], 0).finish();
        let v7276_x_2 = c_l_std_time_formats_iso8601_closed_0();
        ctor(0, [v7276_x_2.clone(), v7276_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_formats_iso8601_closed_0 "Std.Time.Formats.iso8601._closed_0" = {
        let x_1 = G_L_STD_TIME_DATEFORMAT_ENUS.get().clone();
        let x_2 = 0u8;
        ctor(0, [x_1.clone()], 1).u8(0, x_2).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_formats_iso8601_closed_11 "Std.Time.Formats.iso8601._closed_11" = { let x_1 = s("T"); ctor(0, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_formats_iso8601_closed_13 "Std.Time.Formats.iso8601._closed_13" = {
        let v7257_x_1 = nat(2);
        let x_1 = ctor(22, [v7257_x_1.clone()], 0).finish();
        ctor(1, [x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_formats_iso8601_closed_15 "Std.Time.Formats.iso8601._closed_15" = { let x_1 = s(":"); ctor(0, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_formats_iso8601_closed_17 "Std.Time.Formats.iso8601._closed_17" = {
        let v7259_x_1 = nat(2);
        let x_1 = ctor(23, [v7259_x_1.clone()], 0).finish();
        ctor(1, [x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_formats_iso8601_closed_19 "Std.Time.Formats.iso8601._closed_19" = {
        let v7260_x_1 = nat(2);
        let x_1 = ctor(24, [v7260_x_1.clone()], 0).finish();
        ctor(1, [x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_formats_iso8601_closed_2 "Std.Time.Formats.iso8601._closed_2" = {
        let v7255_x_1 = boxed(2);
        let x_1 = ctor(1, [v7255_x_1.clone()], 0).finish();
        ctor(1, [x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_formats_iso8601_closed_4 "Std.Time.Formats.iso8601._closed_4" = { let x_1 = s("-"); ctor(0, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_formats_iso8601_closed_7 "Std.Time.Formats.iso8601._closed_7" = {
        let v7277_x_1 = nat(2);
        let v7278_x_1 = ctor(0, [v7277_x_1.clone()], 0).finish();
        let x_1 = ctor(4, [v7278_x_1.clone()], 0).finish();
        ctor(1, [x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_formats_iso8601_closed_9 "Std.Time.Formats.iso8601._closed_9" = {
        let v7279_x_1 = nat(2);
        let x_1 = ctor(6, [v7279_x_1.clone()], 0).finish();
        ctor(1, [x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Formats.leanDate", module = "Std.Time.Format")] pub c_l_std_time_formats_leandate "Std.Time.Formats.leanDate" = { c_l_std_time_formats_leandate_closed_5() } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_formats_leandate_closed_5 "Std.Time.Formats.leanDate._closed_5" = {
        let v7280_x_1 = boxed(0);
        let v7280_x_2 = c_l_std_time_formats_iso8601_closed_9();
        let v7281_x_1 = ctor(1, [v7280_x_2.clone(), v7280_x_1.clone()], 0).finish();
        let v7281_x_2 = c_l_std_time_formats_iso8601_closed_4();
        let v7282_x_1 = ctor(1, [v7281_x_2.clone(), v7281_x_1.clone()], 0).finish();
        let v7282_x_2 = c_l_std_time_formats_iso8601_closed_7();
        let v7283_x_1 = ctor(1, [v7282_x_2.clone(), v7282_x_1.clone()], 0).finish();
        let v7283_x_2 = c_l_std_time_formats_iso8601_closed_4();
        let v7284_x_1 = ctor(1, [v7283_x_2.clone(), v7283_x_1.clone()], 0).finish();
        let v7284_x_2 = c_l_std_time_formats_iso8601_closed_2();
        let x_1 = ctor(1, [v7284_x_2.clone(), v7284_x_1.clone()], 0).finish();
        let x_2 = c_l_std_time_formats_iso8601_closed_0();
        ctor(0, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Formats.leanDateTime24Hour", module = "Std.Time.Format")] pub c_l_std_time_formats_leandatetime24hour "Std.Time.Formats.leanDateTime24Hour" = {
        let v7285_x_1 = c_l_std_time_formats_datetime24hour_closed_10();
        let v7285_x_2 = c_l_std_time_formats_iso8601_closed_11();
        let v7286_x_1 = ctor(1, [v7285_x_2.clone(), v7285_x_1.clone()], 0).finish();
        let v7286_x_2 = c_l_std_time_formats_iso8601_closed_9();
        let v7287_x_1 = ctor(1, [v7286_x_2.clone(), v7286_x_1.clone()], 0).finish();
        let v7287_x_2 = c_l_std_time_formats_iso8601_closed_4();
        let v7288_x_1 = ctor(1, [v7287_x_2.clone(), v7287_x_1.clone()], 0).finish();
        let v7288_x_2 = c_l_std_time_formats_iso8601_closed_7();
        let v7289_x_1 = ctor(1, [v7288_x_2.clone(), v7288_x_1.clone()], 0).finish();
        let v7289_x_2 = c_l_std_time_formats_iso8601_closed_4();
        let v7290_x_1 = ctor(1, [v7289_x_2.clone(), v7289_x_1.clone()], 0).finish();
        let v7290_x_2 = c_l_std_time_formats_iso8601_closed_2();
        let v7291_x_1 = ctor(1, [v7290_x_2.clone(), v7290_x_1.clone()], 0).finish();
        let v7291_x_2 = c_l_std_time_formats_iso8601_closed_0();
        ctor(0, [v7291_x_2.clone(), v7291_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Formats.leanDateTime24HourNoNanos", module = "Std.Time.Format")] pub c_l_std_time_formats_leandatetime24hournonanos "Std.Time.Formats.leanDateTime24HourNoNanos" = {
        let v7292_x_1 = c_l_std_time_formats_time24hour_closed_4();
        let v7292_x_2 = c_l_std_time_formats_iso8601_closed_11();
        let v7293_x_1 = ctor(1, [v7292_x_2.clone(), v7292_x_1.clone()], 0).finish();
        let v7293_x_2 = c_l_std_time_formats_iso8601_closed_9();
        let v7294_x_1 = ctor(1, [v7293_x_2.clone(), v7293_x_1.clone()], 0).finish();
        let v7294_x_2 = c_l_std_time_formats_iso8601_closed_4();
        let v7295_x_1 = ctor(1, [v7294_x_2.clone(), v7294_x_1.clone()], 0).finish();
        let v7295_x_2 = c_l_std_time_formats_iso8601_closed_7();
        let v7296_x_1 = ctor(1, [v7295_x_2.clone(), v7295_x_1.clone()], 0).finish();
        let v7296_x_2 = c_l_std_time_formats_iso8601_closed_4();
        let v7297_x_1 = ctor(1, [v7296_x_2.clone(), v7296_x_1.clone()], 0).finish();
        let v7297_x_2 = c_l_std_time_formats_iso8601_closed_2();
        let v7298_x_1 = ctor(1, [v7297_x_2.clone(), v7297_x_1.clone()], 0).finish();
        let v7298_x_2 = c_l_std_time_formats_iso8601_closed_0();
        ctor(0, [v7298_x_2.clone(), v7298_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Formats.leanDateTimeWithIdentifier", module = "Std.Time.Format")] pub c_l_std_time_formats_leandatetimewithidentifier "Std.Time.Formats.leanDateTimeWithIdentifier" = {
        let v7318_x_1 = c_l_std_time_formats_leandatetimewithidentifier_closed_8();
        let v7318_x_2 = c_l_std_time_formats_iso8601_closed_19();
        let v7301_x_1 = ctor(1, [v7318_x_2.clone(), v7318_x_1.clone()], 0).finish();
        let v7301_x_2 = c_l_std_time_formats_iso8601_closed_15();
        let v7302_x_1 = ctor(1, [v7301_x_2.clone(), v7301_x_1.clone()], 0).finish();
        let v7302_x_2 = c_l_std_time_formats_iso8601_closed_17();
        let v7303_x_1 = ctor(1, [v7302_x_2.clone(), v7302_x_1.clone()], 0).finish();
        let v7303_x_2 = c_l_std_time_formats_iso8601_closed_15();
        let v7304_x_1 = ctor(1, [v7303_x_2.clone(), v7303_x_1.clone()], 0).finish();
        let v7304_x_2 = c_l_std_time_formats_iso8601_closed_13();
        let v7305_x_1 = ctor(1, [v7304_x_2.clone(), v7304_x_1.clone()], 0).finish();
        let v7305_x_2 = c_l_std_time_formats_iso8601_closed_11();
        let v7306_x_1 = ctor(1, [v7305_x_2.clone(), v7305_x_1.clone()], 0).finish();
        let v7306_x_2 = c_l_std_time_formats_iso8601_closed_9();
        let v7307_x_1 = ctor(1, [v7306_x_2.clone(), v7306_x_1.clone()], 0).finish();
        let v7307_x_2 = c_l_std_time_formats_iso8601_closed_4();
        let v7308_x_1 = ctor(1, [v7307_x_2.clone(), v7307_x_1.clone()], 0).finish();
        let v7308_x_2 = c_l_std_time_formats_iso8601_closed_7();
        let v7309_x_1 = ctor(1, [v7308_x_2.clone(), v7308_x_1.clone()], 0).finish();
        let v7309_x_2 = c_l_std_time_formats_iso8601_closed_4();
        let v7310_x_1 = ctor(1, [v7309_x_2.clone(), v7309_x_1.clone()], 0).finish();
        let v7310_x_2 = c_l_std_time_formats_iso8601_closed_2();
        let v7312_x_1 = ctor(1, [v7310_x_2.clone(), v7310_x_1.clone()], 0).finish();
        let v7312_x_2 = c_l_std_time_formats_iso8601_closed_0();
        ctor(0, [v7312_x_2.clone(), v7312_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_formats_leandatetimewithidentifier_closed_8 "Std.Time.Formats.leanDateTimeWithIdentifier._closed_8" = {
        let v7316_x_1 = boxed(0);
        let v7315_x_1 = s("]");
        let v7316_x_2 = ctor(0, [v7315_x_1.clone()], 0).finish();
        let v7317_x_1 = ctor(1, [v7316_x_2.clone(), v7316_x_1.clone()], 0).finish();
        let v7311_x_1 = 1u8;
        let v7313_x_1 = ctor(30, [], 1).u8(0, v7311_x_1).finish();
        let v7317_x_2 = ctor(1, [v7313_x_1.clone()], 0).finish();
        let x_1 = ctor(1, [v7317_x_2.clone(), v7317_x_1.clone()], 0).finish();
        let v7300_x_1 = s("[");
        let x_2 = ctor(0, [v7300_x_1.clone()], 0).finish();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Formats.leanDateTimeWithIdentifierAndNanos", module = "Std.Time.Format")] pub c_l_std_time_formats_leandatetimewithidentifierandnanos "Std.Time.Formats.leanDateTimeWithIdentifierAndNanos" = {
        let v7319_x_1 = c_l_std_time_formats_leandatetimewithidentifier_closed_8();
        let v7319_x_2 = c_l_std_time_formats_datetime24hour_closed_3();
        let v7320_x_1 = ctor(1, [v7319_x_2.clone(), v7319_x_1.clone()], 0).finish();
        let v7320_x_2 = c_l_std_time_formats_datetime24hour_closed_1();
        let v7325_x_1 = ctor(1, [v7320_x_2.clone(), v7320_x_1.clone()], 0).finish();
        let v7325_x_2 = c_l_std_time_formats_iso8601_closed_19();
        let v7326_x_1 = ctor(1, [v7325_x_2.clone(), v7325_x_1.clone()], 0).finish();
        let v7326_x_2 = c_l_std_time_formats_iso8601_closed_15();
        let v7327_x_1 = ctor(1, [v7326_x_2.clone(), v7326_x_1.clone()], 0).finish();
        let v7327_x_2 = c_l_std_time_formats_iso8601_closed_17();
        let v7328_x_1 = ctor(1, [v7327_x_2.clone(), v7327_x_1.clone()], 0).finish();
        let v7328_x_2 = c_l_std_time_formats_iso8601_closed_15();
        let v7329_x_1 = ctor(1, [v7328_x_2.clone(), v7328_x_1.clone()], 0).finish();
        let v7329_x_2 = c_l_std_time_formats_iso8601_closed_13();
        let v7330_x_1 = ctor(1, [v7329_x_2.clone(), v7329_x_1.clone()], 0).finish();
        let v7330_x_2 = c_l_std_time_formats_iso8601_closed_11();
        let v7331_x_1 = ctor(1, [v7330_x_2.clone(), v7330_x_1.clone()], 0).finish();
        let v7331_x_2 = c_l_std_time_formats_iso8601_closed_9();
        let v7332_x_1 = ctor(1, [v7331_x_2.clone(), v7331_x_1.clone()], 0).finish();
        let v7332_x_2 = c_l_std_time_formats_iso8601_closed_4();
        let v7321_x_1 = ctor(1, [v7332_x_2.clone(), v7332_x_1.clone()], 0).finish();
        let v7321_x_2 = c_l_std_time_formats_iso8601_closed_7();
        let v7322_x_1 = ctor(1, [v7321_x_2.clone(), v7321_x_1.clone()], 0).finish();
        let v7322_x_2 = c_l_std_time_formats_iso8601_closed_4();
        let v7323_x_1 = ctor(1, [v7322_x_2.clone(), v7322_x_1.clone()], 0).finish();
        let v7323_x_2 = c_l_std_time_formats_iso8601_closed_2();
        let v7324_x_1 = ctor(1, [v7323_x_2.clone(), v7323_x_1.clone()], 0).finish();
        let v7324_x_2 = c_l_std_time_formats_iso8601_closed_0();
        ctor(0, [v7324_x_2.clone(), v7324_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Formats.leanDateTimeWithZone", module = "Std.Time.Format")] pub c_l_std_time_formats_leandatetimewithzone "Std.Time.Formats.leanDateTimeWithZone" = {
        let v7342_x_1 = c_l_std_time_formats_leandatetimewithzone_closed_2();
        let v7342_x_2 = c_l_std_time_formats_datetime24hour_closed_3();
        let v7343_x_1 = ctor(1, [v7342_x_2.clone(), v7342_x_1.clone()], 0).finish();
        let v7343_x_2 = c_l_std_time_formats_datetime24hour_closed_1();
        let v7344_x_1 = ctor(1, [v7343_x_2.clone(), v7343_x_1.clone()], 0).finish();
        let v7344_x_2 = c_l_std_time_formats_iso8601_closed_19();
        let v7345_x_1 = ctor(1, [v7344_x_2.clone(), v7344_x_1.clone()], 0).finish();
        let v7345_x_2 = c_l_std_time_formats_iso8601_closed_15();
        let v7346_x_1 = ctor(1, [v7345_x_2.clone(), v7345_x_1.clone()], 0).finish();
        let v7346_x_2 = c_l_std_time_formats_iso8601_closed_17();
        let v7347_x_1 = ctor(1, [v7346_x_2.clone(), v7346_x_1.clone()], 0).finish();
        let v7347_x_2 = c_l_std_time_formats_iso8601_closed_15();
        let v7348_x_1 = ctor(1, [v7347_x_2.clone(), v7347_x_1.clone()], 0).finish();
        let v7348_x_2 = c_l_std_time_formats_iso8601_closed_13();
        let v7335_x_1 = ctor(1, [v7348_x_2.clone(), v7348_x_1.clone()], 0).finish();
        let v7335_x_2 = c_l_std_time_formats_iso8601_closed_11();
        let v7336_x_1 = ctor(1, [v7335_x_2.clone(), v7335_x_1.clone()], 0).finish();
        let v7336_x_2 = c_l_std_time_formats_iso8601_closed_9();
        let v7337_x_1 = ctor(1, [v7336_x_2.clone(), v7336_x_1.clone()], 0).finish();
        let v7337_x_2 = c_l_std_time_formats_iso8601_closed_4();
        let v7338_x_1 = ctor(1, [v7337_x_2.clone(), v7337_x_1.clone()], 0).finish();
        let v7338_x_2 = c_l_std_time_formats_iso8601_closed_7();
        let v7339_x_1 = ctor(1, [v7338_x_2.clone(), v7338_x_1.clone()], 0).finish();
        let v7339_x_2 = c_l_std_time_formats_iso8601_closed_4();
        let v7340_x_1 = ctor(1, [v7339_x_2.clone(), v7339_x_1.clone()], 0).finish();
        let v7340_x_2 = c_l_std_time_formats_iso8601_closed_2();
        let v7341_x_1 = ctor(1, [v7340_x_2.clone(), v7340_x_1.clone()], 0).finish();
        let v7341_x_2 = c_l_std_time_formats_iso8601_closed_0();
        ctor(0, [v7341_x_2.clone(), v7341_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_formats_leandatetimewithzone_closed_2 "Std.Time.Formats.leanDateTimeWithZone._closed_2" = {
        let x_1 = boxed(0);
        let v7333_x_1 = 2u8;
        let v7334_x_1 = ctor(35, [], 1).u8(0, v7333_x_1).finish();
        let x_2 = ctor(1, [v7334_x_1.clone()], 0).finish();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Formats.leanDateTimeWithZoneNoNanos", module = "Std.Time.Format")] pub c_l_std_time_formats_leandatetimewithzonenonanos "Std.Time.Formats.leanDateTimeWithZoneNoNanos" = {
        let v7349_x_1 = c_l_std_time_formats_leandatetimewithzone_closed_2();
        let v7349_x_2 = c_l_std_time_formats_iso8601_closed_19();
        let v7350_x_1 = ctor(1, [v7349_x_2.clone(), v7349_x_1.clone()], 0).finish();
        let v7350_x_2 = c_l_std_time_formats_iso8601_closed_15();
        let v7353_x_1 = ctor(1, [v7350_x_2.clone(), v7350_x_1.clone()], 0).finish();
        let v7353_x_2 = c_l_std_time_formats_iso8601_closed_17();
        let v7354_x_1 = ctor(1, [v7353_x_2.clone(), v7353_x_1.clone()], 0).finish();
        let v7354_x_2 = c_l_std_time_formats_iso8601_closed_15();
        let v7355_x_1 = ctor(1, [v7354_x_2.clone(), v7354_x_1.clone()], 0).finish();
        let v7355_x_2 = c_l_std_time_formats_iso8601_closed_13();
        let v7356_x_1 = ctor(1, [v7355_x_2.clone(), v7355_x_1.clone()], 0).finish();
        let v7356_x_2 = c_l_std_time_formats_iso8601_closed_11();
        let v7357_x_1 = ctor(1, [v7356_x_2.clone(), v7356_x_1.clone()], 0).finish();
        let v7357_x_2 = c_l_std_time_formats_iso8601_closed_9();
        let v7358_x_1 = ctor(1, [v7357_x_2.clone(), v7357_x_1.clone()], 0).finish();
        let v7358_x_2 = c_l_std_time_formats_iso8601_closed_4();
        let v7359_x_1 = ctor(1, [v7358_x_2.clone(), v7358_x_1.clone()], 0).finish();
        let v7359_x_2 = c_l_std_time_formats_iso8601_closed_7();
        let v7360_x_1 = ctor(1, [v7359_x_2.clone(), v7359_x_1.clone()], 0).finish();
        let v7360_x_2 = c_l_std_time_formats_iso8601_closed_4();
        let v7351_x_1 = ctor(1, [v7360_x_2.clone(), v7360_x_1.clone()], 0).finish();
        let v7351_x_2 = c_l_std_time_formats_iso8601_closed_2();
        let v7352_x_1 = ctor(1, [v7351_x_2.clone(), v7351_x_1.clone()], 0).finish();
        let v7352_x_2 = c_l_std_time_formats_iso8601_closed_0();
        ctor(0, [v7352_x_2.clone(), v7352_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Formats.leanTime24Hour", module = "Std.Time.Format")] pub c_l_std_time_formats_leantime24hour "Std.Time.Formats.leanTime24Hour" = {
        let v7361_x_1 = c_l_std_time_formats_datetime24hour_closed_10();
        let v7361_x_2 = c_l_std_time_formats_iso8601_closed_0();
        ctor(0, [v7361_x_2.clone(), v7361_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Formats.leanTime24HourNoNanos", module = "Std.Time.Format")] pub c_l_std_time_formats_leantime24hournonanos "Std.Time.Formats.leanTime24HourNoNanos" = { c_l_std_time_formats_time24hour_closed_5() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Formats.longDateFormat", module = "Std.Time.Format")] pub c_l_std_time_formats_longdateformat "Std.Time.Formats.longDateFormat" = {
        let v7376_x_1 = c_l_std_time_formats_time24hour_closed_4();
        let v7376_x_2 = c_l_std_time_formats_time12hour_closed_3();
        let v7364_x_1 = ctor(1, [v7376_x_2.clone(), v7376_x_1.clone()], 0).finish();
        let v7364_x_2 = c_l_std_time_formats_iso8601_closed_2();
        let v7365_x_1 = ctor(1, [v7364_x_2.clone(), v7364_x_1.clone()], 0).finish();
        let v7365_x_2 = c_l_std_time_formats_longdateformat_closed_3();
        let v7366_x_1 = ctor(1, [v7365_x_2.clone(), v7365_x_1.clone()], 0).finish();
        let v7366_x_2 = c_l_std_time_formats_longdateformat_closed_8();
        let v7367_x_1 = ctor(1, [v7366_x_2.clone(), v7366_x_1.clone()], 0).finish();
        let v7367_x_2 = c_l_std_time_formats_time12hour_closed_3();
        let v7368_x_1 = ctor(1, [v7367_x_2.clone(), v7367_x_1.clone()], 0).finish();
        let v7373_x_1 = c_l_std_time_formats_longdateformat_closed_4();
        let v7374_x_1 = ctor(4, [v7373_x_1.clone()], 0).finish();
        let v7368_x_2 = ctor(1, [v7374_x_1.clone()], 0).finish();
        let v7369_x_1 = ctor(1, [v7368_x_2.clone(), v7368_x_1.clone()], 0).finish();
        let v7369_x_2 = c_l_std_time_formats_longdateformat_closed_3();
        let v7370_x_1 = ctor(1, [v7369_x_2.clone(), v7369_x_1.clone()], 0).finish();
        let v7362_x_1 = 1u8;
        let v7363_x_1 = ctor(12, [], 1).u8(0, v7362_x_1).finish();
        let v7370_x_2 = ctor(1, [v7363_x_1.clone()], 0).finish();
        let v7371_x_1 = ctor(1, [v7370_x_2.clone(), v7370_x_1.clone()], 0).finish();
        let v7371_x_2 = c_l_std_time_formats_iso8601_closed_0();
        ctor(0, [v7371_x_2.clone(), v7371_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_formats_longdateformat_closed_3 "Std.Time.Formats.longDateFormat._closed_3" = { let x_1 = s(", "); ctor(0, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_formats_longdateformat_closed_4 "Std.Time.Formats.longDateFormat._closed_4" = { let x_1 = 1u8; let x_2 = boxed(x_1 as usize); ctor(1, [x_2.clone()], 0).finish() } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_formats_longdateformat_closed_8 "Std.Time.Formats.longDateFormat._closed_8" = {
        let v7375_x_1 = nat(1);
        let x_1 = ctor(6, [v7375_x_1.clone()], 0).finish();
        ctor(1, [x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Formats.rfc822", module = "Std.Time.Format")] pub c_l_std_time_formats_rfc822 "Std.Time.Formats.rfc822" = {
        let v7378_x_1 = c_l_std_time_formats_rfc822_closed_9();
        let v7378_x_2 = c_l_std_time_formats_time12hour_closed_3();
        let v7379_x_1 = ctor(1, [v7378_x_2.clone(), v7378_x_1.clone()], 0).finish();
        let v7379_x_2 = c_l_std_time_formats_asctime_closed_4();
        let v7380_x_1 = ctor(1, [v7379_x_2.clone(), v7379_x_1.clone()], 0).finish();
        let v7380_x_2 = c_l_std_time_formats_time12hour_closed_3();
        let v7381_x_1 = ctor(1, [v7380_x_2.clone(), v7380_x_1.clone()], 0).finish();
        let v7381_x_2 = c_l_std_time_formats_iso8601_closed_9();
        let v7382_x_1 = ctor(1, [v7381_x_2.clone(), v7381_x_1.clone()], 0).finish();
        let v7382_x_2 = c_l_std_time_formats_longdateformat_closed_3();
        let v7383_x_1 = ctor(1, [v7382_x_2.clone(), v7382_x_1.clone()], 0).finish();
        let v7383_x_2 = c_l_std_time_formats_rfc822_closed_1();
        let v7384_x_1 = ctor(1, [v7383_x_2.clone(), v7383_x_1.clone()], 0).finish();
        let v7384_x_2 = c_l_std_time_formats_iso8601_closed_0();
        ctor(0, [v7384_x_2.clone(), v7384_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_formats_rfc822_closed_1 "Std.Time.Formats.rfc822._closed_1" = {
        let v7377_x_1 = c_l_std_time_formats_asctime_closed_2();
        let x_1 = ctor(13, [v7377_x_1.clone()], 0).finish();
        ctor(1, [x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_formats_rfc822_closed_9 "Std.Time.Formats.rfc822._closed_9" = {
        let v7385_x_1 = c_l_std_time_formats_datetimewithzone_closed_2();
        let v7385_x_2 = c_l_std_time_formats_time12hour_closed_3();
        let v7386_x_1 = ctor(1, [v7385_x_2.clone(), v7385_x_1.clone()], 0).finish();
        let v7386_x_2 = c_l_std_time_formats_iso8601_closed_19();
        let v7387_x_1 = ctor(1, [v7386_x_2.clone(), v7386_x_1.clone()], 0).finish();
        let v7387_x_2 = c_l_std_time_formats_iso8601_closed_15();
        let v7388_x_1 = ctor(1, [v7387_x_2.clone(), v7387_x_1.clone()], 0).finish();
        let v7388_x_2 = c_l_std_time_formats_iso8601_closed_17();
        let v7389_x_1 = ctor(1, [v7388_x_2.clone(), v7388_x_1.clone()], 0).finish();
        let v7389_x_2 = c_l_std_time_formats_iso8601_closed_15();
        let v7390_x_1 = ctor(1, [v7389_x_2.clone(), v7389_x_1.clone()], 0).finish();
        let v7390_x_2 = c_l_std_time_formats_iso8601_closed_13();
        let v7391_x_1 = ctor(1, [v7390_x_2.clone(), v7390_x_1.clone()], 0).finish();
        let v7391_x_2 = c_l_std_time_formats_time12hour_closed_3();
        let x_1 = ctor(1, [v7391_x_2.clone(), v7391_x_1.clone()], 0).finish();
        let x_2 = c_l_std_time_formats_iso8601_closed_2();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Formats.rfc850", module = "Std.Time.Format")] pub c_l_std_time_formats_rfc850 "Std.Time.Formats.rfc850" = {
        let v7392_x_1 = c_l_std_time_formats_rfc822_closed_9();
        let v7392_x_2 = c_l_std_time_formats_iso8601_closed_4();
        let v7393_x_1 = ctor(1, [v7392_x_2.clone(), v7392_x_1.clone()], 0).finish();
        let v7393_x_2 = c_l_std_time_formats_iso8601_closed_7();
        let v7394_x_1 = ctor(1, [v7393_x_2.clone(), v7393_x_1.clone()], 0).finish();
        let v7394_x_2 = c_l_std_time_formats_iso8601_closed_4();
        let v7395_x_1 = ctor(1, [v7394_x_2.clone(), v7394_x_1.clone()], 0).finish();
        let v7395_x_2 = c_l_std_time_formats_iso8601_closed_9();
        let v7396_x_1 = ctor(1, [v7395_x_2.clone(), v7395_x_1.clone()], 0).finish();
        let v7396_x_2 = c_l_std_time_formats_longdateformat_closed_3();
        let v7397_x_1 = ctor(1, [v7396_x_2.clone(), v7396_x_1.clone()], 0).finish();
        let v7397_x_2 = c_l_std_time_formats_rfc822_closed_1();
        let v7398_x_1 = ctor(1, [v7397_x_2.clone(), v7397_x_1.clone()], 0).finish();
        let v7398_x_2 = c_l_std_time_formats_iso8601_closed_0();
        ctor(0, [v7398_x_2.clone(), v7398_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Formats.sqlDate", module = "Std.Time.Format")] pub c_l_std_time_formats_sqldate "Std.Time.Formats.sqlDate" = { c_l_std_time_formats_leandate_closed_5() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Formats.time12Hour", module = "Std.Time.Format")] pub c_l_std_time_formats_time12hour "Std.Time.Formats.time12Hour" = {
        let v7408_x_1 = boxed(0);
        let v7406_x_1 = 0u8;
        let v7407_x_1 = ctor(16, [], 1).u8(0, v7406_x_1).finish();
        let v7408_x_2 = ctor(1, [v7407_x_1.clone()], 0).finish();
        let v7409_x_1 = ctor(1, [v7408_x_2.clone(), v7408_x_1.clone()], 0).finish();
        let v7409_x_2 = c_l_std_time_formats_time12hour_closed_3();
        let v7410_x_1 = ctor(1, [v7409_x_2.clone(), v7409_x_1.clone()], 0).finish();
        let v7410_x_2 = c_l_std_time_formats_iso8601_closed_19();
        let v7411_x_1 = ctor(1, [v7410_x_2.clone(), v7410_x_1.clone()], 0).finish();
        let v7411_x_2 = c_l_std_time_formats_iso8601_closed_15();
        let v7401_x_1 = ctor(1, [v7411_x_2.clone(), v7411_x_1.clone()], 0).finish();
        let v7401_x_2 = c_l_std_time_formats_iso8601_closed_17();
        let v7402_x_1 = ctor(1, [v7401_x_2.clone(), v7401_x_1.clone()], 0).finish();
        let v7402_x_2 = c_l_std_time_formats_iso8601_closed_15();
        let v7403_x_1 = ctor(1, [v7402_x_2.clone(), v7402_x_1.clone()], 0).finish();
        let v7399_x_1 = nat(2);
        let v7400_x_1 = ctor(19, [v7399_x_1.clone()], 0).finish();
        let v7403_x_2 = ctor(1, [v7400_x_1.clone()], 0).finish();
        let v7404_x_1 = ctor(1, [v7403_x_2.clone(), v7403_x_1.clone()], 0).finish();
        let v7404_x_2 = c_l_std_time_formats_iso8601_closed_0();
        ctor(0, [v7404_x_2.clone(), v7404_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_formats_time12hour_closed_3 "Std.Time.Formats.time12Hour._closed_3" = { let x_1 = s(" "); ctor(0, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Formats.time24Hour", module = "Std.Time.Format")] pub c_l_std_time_formats_time24hour "Std.Time.Formats.time24Hour" = { c_l_std_time_formats_time24hour_closed_5() } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_formats_time24hour_closed_4 "Std.Time.Formats.time24Hour._closed_4" = {
        let v7412_x_1 = boxed(0);
        let v7412_x_2 = c_l_std_time_formats_iso8601_closed_19();
        let v7413_x_1 = ctor(1, [v7412_x_2.clone(), v7412_x_1.clone()], 0).finish();
        let v7413_x_2 = c_l_std_time_formats_iso8601_closed_15();
        let v7414_x_1 = ctor(1, [v7413_x_2.clone(), v7413_x_1.clone()], 0).finish();
        let v7414_x_2 = c_l_std_time_formats_iso8601_closed_17();
        let v7415_x_1 = ctor(1, [v7414_x_2.clone(), v7414_x_1.clone()], 0).finish();
        let v7415_x_2 = c_l_std_time_formats_iso8601_closed_15();
        let x_1 = ctor(1, [v7415_x_2.clone(), v7415_x_1.clone()], 0).finish();
        let x_2 = c_l_std_time_formats_iso8601_closed_13();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_formats_time24hour_closed_5 "Std.Time.Formats.time24Hour._closed_5" = {
        let x_1 = c_l_std_time_formats_time24hour_closed_4();
        let x_2 = c_l_std_time_formats_iso8601_closed_0();
        ctor(0, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.PlainDate.instRepr", module = "Std.Time.Format")] pub c_l_std_time_plaindate_instrepr "Std.Time.PlainDate.instRepr" = { obj(p_l_std_time_plaindate_instrepr_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.PlainDate.instToString", module = "Std.Time.Format")] pub c_l_std_time_plaindate_insttostring "Std.Time.PlainDate.instToString" = { obj(p_l_std_time_plaindate_toleandatestring_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.PlainDateTime.instRepr", module = "Std.Time.Format")] pub c_l_std_time_plaindatetime_instrepr "Std.Time.PlainDateTime.instRepr" = { obj(p_l_std_time_plaindatetime_instrepr_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.PlainDateTime.instToString", module = "Std.Time.Format")] pub c_l_std_time_plaindatetime_insttostring "Std.Time.PlainDateTime.instToString" = { obj(p_l_std_time_plaindatetime_toleandatetimestring_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.PlainTime.instRepr", module = "Std.Time.Format")] pub c_l_std_time_plaintime_instrepr "Std.Time.PlainTime.instRepr" = { obj(p_l_std_time_plaintime_instrepr_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.PlainTime.instToString", module = "Std.Time.Format")] pub c_l_std_time_plaintime_insttostring "Std.Time.PlainTime.instToString" = { obj(p_l_std_time_plaintime_toleantime24hour_0()) } }
}
pub mod date_format;
