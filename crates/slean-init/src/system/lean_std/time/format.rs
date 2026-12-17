//! `Std.Time.Format` (src/Std/Time/Format.lean) with the format engine of
//! src/Std/Time/Format/Basic.lean, Modifier.lean and DateFormat.lean: the format strings'
//! parser (`GenericFormat.spec`), the formatter of a `DateTime` (`GenericFormat.format`, US
//! English symbols, weeks starting on Sunday with at least one day in the first) and the
//! `MM-dd-uuuu` and `uuuu-MM-dd` date parsers, with Lean's own error messages (`offset N: …`).
//! The date arithmetic is Std/Time/Date/PlainDate.lean's.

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

// ----- Std/Time/Date/PlainDate.lean on plain integers (month and day 1-based, weekdays 1 for
// Monday to 7 for Sunday)

/// `Year.Offset.isLeap`.
pub(crate) fn is_leap(y: i64) -> bool {
    y.rem_euclid(4) == 0 && (y.rem_euclid(100) != 0 || y.rem_euclid(400) == 0)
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

/// `PlainDate.toEpochDay` (Lean's `tdiv`, truncating, is Rust's `/`).
pub(crate) fn to_epoch_day(y: i64, m: i64, d: i64) -> i64 {
    let y = if m > 2 { y } else { y - 1 };
    let era = (if y >= 0 { y } else { y - 399 }) / 400;
    let yoe = y - era * 400;
    let doy = (153 * (m + if m > 2 { -3 } else { 9 }) + 2) / 5 + d - 1;
    let doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;
    era * 146097 + doe - 719468
}

/// `Bounded.LE.ofNatWrapping v` into `[lo, hi]`.
fn wrap(v: i64, lo: i64, hi: i64) -> i64 {
    (v - lo).rem_euclid(hi - lo + 1) + lo
}

/// `PlainDate.weekday`'s ordinal.
pub(crate) fn weekday(y: i64, m: i64, d: i64) -> i64 {
    let days = to_epoch_day(y, m, d);
    let res = if days >= -4 {
        (days + 4).rem_euclid(7)
    } else {
        (days + 5).rem_euclid(7) + 6
    };
    wrap(res, 1, 7)
}

/// `PlainDate.dayOfYear` (`ValidDate.dayOfYear`).
fn day_of_year(y: i64, m: i64, d: i64) -> i64 {
    let leap = is_leap(y);
    (1..m).map(|k| days_in_month(leap, k)).sum::<i64>() + d
}

/// `startOfWeekBasedYear year firstDay minimalDays`, as an epoch day.
fn start_of_week_based_year(y: i64, first: i64, min_days: i64) -> i64 {
    let jan1 = to_epoch_day(y, 1, 1);
    // `localizedDayOfWeek`: `(weekday - firstDay) emod 7`
    let local = (weekday(y, 1, 1) - first).rem_euclid(7);
    let days_in_new_year_week = 7 - local;
    let week_start = jan1 - local;
    if days_in_new_year_week >= min_days {
        week_start
    } else {
        week_start + 7
    }
}

/// `PlainDate.weekOfYear`.
fn week_of_year(y: i64, m: i64, d: i64, first: i64, min_days: i64) -> i64 {
    let day = to_epoch_day(y, m, d);
    let this = start_of_week_based_year(y, first, min_days);
    let interval = if day < this {
        day - start_of_week_based_year(y - 1, first, min_days)
    } else if day >= start_of_week_based_year(y + 1, first, min_days) {
        return 1;
    } else {
        day - this
    };
    wrap(interval, 0, 370).div_euclid(7) + 1
}

/// `PlainDate.weekYear`.
fn week_year(y: i64, m: i64, d: i64, first: i64, min_days: i64) -> i64 {
    let day = to_epoch_day(y, m, d);
    if day < start_of_week_based_year(y, first, min_days) {
        y - 1
    } else if day >= start_of_week_based_year(y + 1, first, min_days) {
        y + 1
    } else {
        y
    }
}

/// `PlainDate.weekOfMonth`.
fn week_of_month(y: i64, m: i64, d: i64, first: i64) -> i64 {
    let day1 = weekday(y, m, 1);
    let offset = (day1 - first + 7).rem_euclid(7);
    (d - 1 + offset).div_euclid(7) + 1
}

// ----- Basic.lean's pretty printer

/// `leftPadAscii n '0' s`.
fn left_pad(n: usize, s: &str) -> String {
    let len = s.chars().count();
    format!("{}{s}", "0".repeat(n.saturating_sub(len)))
}

/// `pad size n` (`cut` false: a longer number is kept whole).
fn pad(size: usize, n: i128) -> String {
    let (sign, n) = if n < 0 { ("-", -n) } else { ("", n) };
    let num = n.to_string();
    if num.len() > size {
        format!("{sign}{num}")
    } else {
        format!("{sign}{}", left_pad(size, &num))
    }
}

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
    }
    out
}

/// The fields of a `DateTime` the formatter reads (its local date and time, its zone).
struct Fields {
    y: i64,
    m: i64,
    d: i64,
    hour: i64,
    minute: i64,
    second: i64,
    nano: i64,
    offset: i64,
    name: String,
    abbreviation: String,
}

fn int(o: &lean_obj::Obj) -> i64 {
    Int::cast_ref(o).to_i64().unwrap_or(0)
}

impl Fields {
    fn of(dt: &DateTime) -> Fields {
        let pdt: &PlainDateTime = LThunk::<PlainDateTime>::cast_ref(dt.date().as_obj()).get();
        let date: &PlainDate = pdt.date();
        let time: &PlainTime = pdt.time();
        let tz: &TimeZone = dt.timezone();
        Fields {
            y: date.year().to_i64().unwrap_or(0),
            m: int(date.month()),
            d: int(date.day()),
            hour: int(time.hour()),
            minute: int(time.minute()),
            second: int(time.second()),
            nano: int(time.nanosecond()),
            offset: int(tz.offset().second().as_obj()),
            name: tz.name().as_str().to_string(),
            abbreviation: tz.abbreviation().as_str().to_string(),
        }
    }

    /// The zone's name or abbreviation, or `GMT±hh:mm` when it is an offset (`dateFromModifier`'s
    /// zone cases).
    fn zone_text(&self, s: &str) -> String {
        if s.starts_with('+') || s.starts_with('-') {
            format!("GMT{}", to_iso_string(self.offset, 0, 1, true))
        } else {
            s.to_string()
        }
    }
}

/// `formatWith dateformat modifier (dateFromModifier dateformat date)`, for `DateFormat.enUS`.
fn format_modifier(m: Modifier, f: &Fields) -> String {
    let (y, mo, d) = (f.y, f.m, f.d);
    let year_of_era = |v: i64| if v <= 0 { -v + 1 } else { v };
    let fmt_year = |fmt: YearFmt, v: i64| match fmt {
        YearFmt::Any => pad(0, v.into()),
        YearFmt::TwoDigit => pad(2, v.rem_euclid(100).into()),
        YearFmt::FourDigit => pad(4, v.into()),
        YearFmt::Extended(n) => pad(n, v.into()),
    };
    let era = usize::from(y >= 1);
    let quarter = (mo - 1).div_euclid(3) + 1;
    let wd = weekday(y, mo, d);
    let wdi = (wd - 1) as usize;
    let num_text = |nt: NumText, v: i64, names: [&[&str]; 3], two: &dyn Fn() -> String| match nt {
        NumText::Num(p) => pad(p, v.into()),
        NumText::Text(Text::Short) => names[0][(v - 1) as usize].to_string(),
        NumText::Text(Text::Full) => names[1][(v - 1) as usize].to_string(),
        NumText::Text(Text::Narrow) => names[2][(v - 1) as usize].to_string(),
        NumText::Text(Text::TwoLetterShort) => two(),
    };
    let weekday_text = |t: Text| match t {
        Text::Short => WEEKDAY_SHORT[wdi],
        Text::Full => WEEKDAY_LONG[wdi],
        Text::Narrow => WEEKDAY_NARROW[wdi],
        Text::TwoLetterShort => WEEKDAY_TWO_LETTER[wdi],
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
        Modifier::LowerY(fmt) => fmt_year(fmt, year_of_era(y)),
        Modifier::U(fmt) => fmt_year(fmt, y),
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
        Modifier::UpperQ(nt) | Modifier::LowerQ(nt) => num_text(
            nt,
            quarter,
            [&QUARTER_SHORT, &QUARTER_LONG, &QUARTER_NARROW],
            // `formatQuarterNumber`
            &|| quarter.to_string(),
        ),
        Modifier::LowerW(p) => pad(p, week_of_year(y, mo, d, FIRST_DAY, MIN_DAYS).into()),
        Modifier::UpperW(p) => pad(p, week_of_month(y, mo, d, FIRST_DAY).into()),
        Modifier::UpperE(t) => weekday_text(t).to_string(),
        Modifier::LowerE(nt) | Modifier::LowerC(nt) => match nt {
            NumText::Num(p) => pad(p, ((wd - FIRST_DAY + 7).rem_euclid(7) + 1).into()),
            NumText::Text(t) => weekday_text(t).to_string(),
        },
        Modifier::UpperF(p) => pad(p, ((d - 1).div_euclid(7) + 1).into()),
        Modifier::LowerA(t) => {
            let pm = f.hour >= 12;
            match t {
                Text::Narrow => {
                    if pm {
                        "p"
                    } else {
                        "a"
                    }
                }
                _ => {
                    if pm {
                        "PM"
                    } else {
                        "AM"
                    }
                }
            }
            .to_string()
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
            match t {
                Text::Narrow => EXT_PERIOD_NARROW[i],
                _ => EXT_PERIOD_SHORT[i],
            }
            .to_string()
        }
        // `HourMarker.toRelative`: 12 for 0 and 12
        Modifier::LowerH(p) => {
            let h = f.hour % 12;
            pad(p, (if h == 0 { 12 } else { h }).into())
        }
        Modifier::UpperK(p) => pad(p, (f.hour % 12).into()),
        // `shiftTo1BasedHour`: 24 for 0
        Modifier::LowerK(p) => pad(p, (if f.hour == 0 { 24 } else { f.hour }).into()),
        Modifier::UpperH(p) => pad(p, f.hour.into()),
        Modifier::LowerM(p) => pad(p, f.minute.into()),
        Modifier::LowerS(p) => pad(p, f.second.into()),
        Modifier::UpperS(None) => pad(9, f.nano.into()),
        Modifier::UpperS(Some(n)) => left_pad(9, &f.nano.to_string()).chars().take(n).collect(),
        Modifier::UpperA(p) => {
            let ms = (f.hour * 3600 + f.minute * 60 + f.second) * 1000 + f.nano / 1_000_000;
            pad(p, ms.into())
        }
        Modifier::LowerN(p) => pad(p, f.nano.into()),
        Modifier::UpperN(p) => {
            let ns = i128::from(f.hour * 3600 + f.minute * 60 + f.second) * 1_000_000_000
                + i128::from(f.nano);
            pad(p, ns)
        }
        Modifier::UpperV(0) => "unk".to_string(),
        Modifier::UpperV(_) => f.zone_text(&f.name),
        Modifier::LowerZ(false) | Modifier::LowerV(false) => f.zone_text(&f.abbreviation),
        Modifier::LowerZ(true) | Modifier::LowerV(true) => f.zone_text(&f.name),
        Modifier::UpperO(false) => {
            if f.offset == 0 {
                "GMT".to_string()
            } else {
                let (sign, t) = if f.offset >= 0 {
                    ("+", f.offset)
                } else {
                    ("-", -f.offset)
                };
                let (h, m) = (t / 3600 % 24, t / 60 % 60);
                if m == 0 {
                    format!("GMT{sign}{h}")
                } else {
                    format!("GMT{sign}{h}:{}", left_pad(2, &m.to_string()))
                }
            }
        }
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
        Modifier::UpperZ(OffsetZ::HourMinuteSecondColon) => {
            if f.offset == 0 {
                "Z".to_string()
            } else {
                to_iso_string(f.offset, 0, 2, true)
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

/// `Std.Time.PlainDate.toLeanDateString input`: `uuuu-MM-dd`.
#[lean_obj::lean_export("Std.Time.PlainDate.toLeanDateString")]
pub fn to_lean_date_string(input: PlainDate) -> LString {
    let y = input.year().to_i64().unwrap_or(0);
    let (m, d) = (int(input.month()), int(input.day()));
    LString::new(&format!(
        "{}-{}-{}",
        pad(4, y.into()),
        pad(2, m.into()),
        pad(2, d.into())
    ))
}

// ----- Basic.lean's parsers, for the `MM-dd-uuuu` and `uuuu-MM-dd` formats

/// `exactlyChars (satisfy Char.isDigit) n` then `String.toNat!`.
fn parse_num(s: &str, at: usize, n: usize) -> Result<(u64, usize), ParseError> {
    let mut pos = at;
    let mut v: u64 = 0;
    for _ in 0..n {
        match s[pos..].chars().next() {
            None => return err(pos, "unexpected end of input"),
            Some(c) if c.is_ascii_digit() => {
                v = v
                    .saturating_mul(10)
                    .saturating_add(u64::from(c as u8 - b'0'));
                pos += 1;
            }
            Some(_) => return err(pos, "condition not satisfied"),
        }
    }
    Ok((v, pos))
}

/// `parseNatToBounded (parseFlexibleNum 2)` into `[lo, hi]`.
fn parse_bounded(s: &str, at: usize, lo: u64, hi: u64) -> Result<(i64, usize), ParseError> {
    let (v, pos) = parse_num(s, at, 2)?;
    if lo <= v && v <= hi {
        Ok((v as i64, pos))
    } else {
        err(
            pos,
            format!("need a natural number in the interval of {lo} to {hi}"),
        )
    }
}

/// `parseSigned (parseNum 4)`: the year of `uuuu`.
fn parse_year(s: &str, at: usize) -> Result<(i64, usize), ParseError> {
    let (neg, at) = if s[at..].starts_with('-') {
        (true, at + 1)
    } else {
        (false, at)
    };
    let (v, pos) = parse_num(s, at, 4)?;
    Ok((if neg { -(v as i64) } else { v as i64 }, pos))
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
    if d > days_in_month(is_leap(y), m) {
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
    let (y, m, d) = (
        Int::cast_ref(&year).to_i64().unwrap_or(0),
        Int::cast_ref(&month).to_i64().unwrap_or(0),
        Int::cast_ref(&day).to_i64().unwrap_or(0),
    );
    if d <= days_in_month(is_leap(y), m) {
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
            y,
            m,
            d,
            hour: h,
            minute: mi,
            second: s,
            nano: ns,
            offset: off,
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
        assert_eq!(to_epoch_day(1970, 1, 1), 0);
        assert_eq!(weekday(1970, 1, 1), 4);
        assert_eq!(weekday(1969, 12, 28), 7);
        assert_eq!(weekday(2024, 12, 31), 2);
        assert_eq!(week_of_year(2024, 12, 31, 7, 1), 1);
        assert_eq!(week_year(2024, 12, 31, 7, 1), 2025);
        assert_eq!(week_of_year(2026, 12, 14, 7, 1), 51);
        assert_eq!(day_of_year(2024, 12, 31), 366);
        assert_eq!(week_of_month(2026, 12, 14, 7), 3);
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
        y: date.map_or(0, |d| d.year().to_i64().unwrap_or(0)),
        m: date.map_or(0, |d| int(d.month())),
        d: date.map_or(0, |d| int(d.day())),
        hour: int(time.hour()),
        minute: int(time.minute()),
        second: int(time.second()),
        nano: int(time.nanosecond()),
        offset: 0,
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
    let format = crate::gen_constants::c_l_std_time_formats_iso8601();
    match super::parse::generic_parse(&format, None, input.as_str()) {
        Ok(date) => Except::ok(date),
        Err(e) => Except::error(LString::new(&e)),
    }
}
