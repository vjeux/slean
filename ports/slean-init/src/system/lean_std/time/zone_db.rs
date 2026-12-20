//! Std.Time's time zone database and zone rules lookups:
//! - TZif files (src/Std/Time/Zoned/Database/TzIf.lean), parsed with Std.Internal.Parsec.ByteArray's
//!   semantics (an alternative is tried only when the parser before it failed without consuming
//!   input; errors carry their offset);
//! - the POSIX TZ strings of their footers (Zoned/Database/PosixTz.lean), with
//!   Std.Internal.Parsec.String's;
//! - their conversion to `ZoneRules` (Zoned/Database/Basic.lean);
//! - the local zone rules of the TZdb and Windows databases (Zoned/Database/TZdb.lean, Windows.lean,
//!   Database.lean);
//! - the local time type in effect at a timestamp or a wall time (Zoned/ZoneRules.lean).

use lean_obj::{Int, LArray, LString, Obj, Value as _};
use lean_types::init::system::file_path::{FilePath, FilePathApi as _};
use lean_types::init::system::io_error::Error;
use lean_types::lean_std::time::internal::unit_val::UnitVal;
use lean_types::lean_std::time::zoned::recurring_rule::{
    DaylightSavingRule, DaylightSavingRuleApi as _, RecurringRule, RecurringRuleApi as _,
    TransitionRule, TransitionRuleApi as _, TransitionSpec, TransitionSpecApi as _,
};
use lean_types::lean_std::time::zoned::time_zone::{Offset, TimeZone, TimeZoneApi as _};
use lean_types::lean_std::time::zoned::zone_rules::{
    LocalTimeType, LocalTimeTypeApi as _, StdWall, Transition, TransitionApi as _, UTLocal,
    ZoneRules, ZoneRulesApi as _,
};
use lean_types::{Option as LOption, OptionApi as _};

type IoResult<T> = Result<T, Error>;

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

fn int_of(o: &Obj) -> i128 {
    let i = Int::cast_ref(o);
    i.to_i64()
        .map_or_else(|| i.to_string().parse().unwrap_or(0), i128::from)
}

fn offset(seconds: i128) -> Offset {
    Offset::from_obj(int_obj(seconds))
}

fn unit_val(v: i128) -> UnitVal {
    UnitVal::from_obj(int_obj(v))
}

fn user_error(msg: &str) -> Error {
    crate::system::init::system::io_error::user_error(LString::new(msg))
}

/// `Offset.toIsoString offset true`.
fn iso(seconds: i128) -> LString {
    super::zoned::offset_to_iso_string(offset(seconds), true)
}

// ----- `Std.Internal.Parsec.ByteArray`

/// A parser's answer: the offset after it and its value, or the offset where it failed and why.
type Pr<T> = Result<(usize, T), (usize, String)>;

const EOF: &str = "unexpected end of input";

/// `take n`.
fn take(b: &[u8], i: usize, n: usize) -> Pr<&[u8]> {
    if b.len() - i < n {
        Err((i, EOF.into()))
    } else {
        Ok((i + n, &b[i..i + n]))
    }
}

/// `pu8` (`any`).
fn pu8(b: &[u8], i: usize) -> Pr<u8> {
    take(b, i, 1).map(|(j, s)| (j, s[0]))
}

/// `pu32`: big-endian.
fn pu32(b: &[u8], i: usize) -> Pr<u32> {
    take(b, i, 4).map(|(j, s)| (j, u32::from_be_bytes([s[0], s[1], s[2], s[3]])))
}

/// `pi32`: big-endian, two's complement (`toInt32`).
fn pi32(b: &[u8], i: usize) -> Pr<i128> {
    pu32(b, i).map(|(j, n)| (j, i128::from(n as i32)))
}

/// `pi64`: big-endian, two's complement (`toInt64`).
fn pi64(b: &[u8], i: usize) -> Pr<i128> {
    take(b, i, 8).map(|(j, s)| {
        let a: [u8; 8] = s.try_into().expect("eight bytes");
        (j, i128::from(i64::from_be_bytes(a)))
    })
}

/// `pstring "TZif"` (`skipBytes`): a mismatch fails where it is found, after the bytes that
/// matched.
fn pstring(b: &[u8], i: usize, lit: &[u8]) -> Pr<()> {
    for (k, &want) in lit.iter().enumerate() {
        match b.get(i + k) {
            None => return Err((i + k, EOF.into())),
            Some(&got) if got != want => {
                return Err((i + k, format!("expected byte {want}, got {got}")));
            }
            Some(_) => {}
        }
    }
    Ok((i + lit.len(), ()))
}

/// `manyN n p`.
fn many_n<T>(b: &[u8], mut i: usize, n: u32, p: impl Fn(&[u8], usize) -> Pr<T>) -> Pr<Vec<T>> {
    let mut out = Vec::new();
    for _ in 0..n {
        let (j, x) = p(b, i)?;
        out.push(x);
        i = j;
    }
    Ok((i, out))
}

// ----- TZif (src/Std/Time/Zoned/Database/TzIf.lean)

struct Header {
    version: u8,
    isutcnt: u32,
    isstdcnt: u32,
    leapcnt: u32,
    timecnt: u32,
    typecnt: u32,
    charcnt: u32,
}

struct RawLocalTimeType {
    gmt_offset: i128,
    is_dst: bool,
    abbreviation_index: u8,
}

struct TzIfV1 {
    header: Header,
    transition_times: Vec<i128>,
    transition_indices: Vec<u8>,
    local_time_types: Vec<RawLocalTimeType>,
    abbreviations: Vec<String>,
    std_wall_indicators: Vec<bool>,
    ut_local_indicators: Vec<bool>,
}

/// `parseHeader`.
fn parse_header(b: &[u8], i: usize) -> Pr<Header> {
    let (i, ()) = pstring(b, i, b"TZif")?;
    let (i, version) = pu8(b, i)?;
    let (i, _) = take(b, i, 15)?;
    let (i, isutcnt) = pu32(b, i)?;
    let (i, isstdcnt) = pu32(b, i)?;
    let (i, leapcnt) = pu32(b, i)?;
    let (i, timecnt) = pu32(b, i)?;
    let (i, typecnt) = pu32(b, i)?;
    let (i, charcnt) = pu32(b, i)?;
    let header = Header {
        version,
        isutcnt,
        isstdcnt,
        leapcnt,
        timecnt,
        typecnt,
        charcnt,
    };
    Ok((i, header))
}

/// `parseAbbreviations times n`: for each local time type, the characters from its index up to
/// the next NUL (as Lean reads them: a run that reaches the end without a NUL carries over into
/// the next type's).
fn parse_abbreviations(b: &[u8], i: usize, times: &[RawLocalTimeType], n: u32) -> Pr<Vec<String>> {
    let (i, chars) = many_n(b, i, n, pu8)?;
    let mut strings = Vec::new();
    let mut current = String::new();
    for time in times {
        for &c in chars.iter().skip(usize::from(time.abbreviation_index)) {
            if c == 0 {
                strings.push(std::mem::take(&mut current));
                break;
            }
            current.push(char::from(c));
        }
    }
    Ok((i, strings))
}

/// `parseTZifV1` (`wide`: `parseTZifV2`'s 64-bit transition times and leap seconds).
fn parse_body(b: &[u8], i: usize, wide: bool) -> Pr<TzIfV1> {
    let time = |b: &[u8], i: usize| if wide { pi64(b, i) } else { pi32(b, i) };
    let (i, header) = parse_header(b, i)?;
    let (i, transition_times) = many_n(b, i, header.timecnt, time)?;
    let (i, transition_indices) = many_n(b, i, header.timecnt, pu8)?;
    let (i, local_time_types) = many_n(b, i, header.typecnt, |b, i| {
        let (i, gmt_offset) = pi32(b, i)?;
        let (i, is_dst) = pu8(b, i)?;
        let (i, abbreviation_index) = pu8(b, i)?;
        let t = RawLocalTimeType {
            gmt_offset,
            is_dst: is_dst != 0,
            abbreviation_index,
        };
        Ok((i, t))
    })?;
    let (i, abbreviations) = parse_abbreviations(b, i, &local_time_types, header.charcnt)?;
    // leap seconds: a transition time, then a 32-bit correction (read, and unused by the rules)
    let (i, _leaps) = many_n(b, i, header.leapcnt, |b, i| {
        let (i, _) = time(b, i)?;
        pi32(b, i)
    })?;
    let (i, std_wall_indicators) = many_n(b, i, header.isstdcnt, |b, i| {
        pu8(b, i).map(|(j, v)| (j, v != 0))
    })?;
    let (i, ut_local_indicators) = many_n(b, i, header.isutcnt, |b, i| {
        pu8(b, i).map(|(j, v)| (j, v != 0))
    })?;
    let v1 = TzIfV1 {
        header,
        transition_times,
        transition_indices,
        local_time_types,
        abbreviations,
        std_wall_indicators,
        ut_local_indicators,
    };
    Ok((i, v1))
}

/// `parseFooter`: a newline, then the bytes up to the next newline (as Latin-1 characters); `none`
/// when the first byte is not a newline.
fn parse_footer(b: &[u8], i: usize) -> Pr<Option<String>> {
    let (i, c) = pu8(b, i)?;
    if c != 0x0A {
        return Ok((i, None));
    }
    let end = b[i..]
        .iter()
        .position(|&c| c == 0x0A)
        .map_or(b.len(), |k| i + k);
    Ok((
        end,
        Some(b[i..end].iter().map(|&c| char::from(c)).collect()),
    ))
}

/// `TZif.parse` run on `bin`: the version 1 data, then the version 2 data if any (`optional`: absent
/// when its header fails without consuming input). `Err` is `Parser.run`'s message.
fn parse_tzif(bin: &[u8]) -> Result<(TzIfV1, Option<(TzIfV1, Option<String>)>), String> {
    let run = || -> Pr<(TzIfV1, Option<(TzIfV1, Option<String>)>)> {
        let (i, v1) = parse_body(bin, 0, false)?;
        let v2 = parse_body(bin, i, true).and_then(|(j, v2)| {
            let (j, footer) = parse_footer(bin, j)?;
            Ok((j, (v2, footer)))
        });
        match v2 {
            Ok((j, v2)) => Ok((j, (v1, Some(v2)))),
            Err((j, _)) if j == i => Ok((i, (v1, None))),
            Err(e) => Err(e),
        }
    };
    run()
        .map(|(_, v)| v)
        .map_err(|(at, msg)| format!("offset {at}: {msg}"))
}

// ----- `ZoneRules` of a TZif (src/Std/Time/Zoned/Database/Basic.lean)

/// `convertLocalTimeType index tz identifier`.
fn convert_local_time_type(index: usize, tz: &TzIfV1, identifier: &str) -> Option<LocalTimeType> {
    let local = tz.local_time_types.get(index)?;
    let abbreviation = tz
        .abbreviations
        .get(index)
        .map_or_else(|| iso(local.gmt_offset), |s| LString::new(s));
    // missing indicators are `true`: standard, UT
    let wall = if tz.std_wall_indicators.get(index).copied().unwrap_or(true) {
        StdWall::Standard
    } else {
        StdWall::Wall
    };
    let ut_local = if tz.ut_local_indicators.get(index).copied().unwrap_or(true) {
        UTLocal::Ut
    } else {
        UTLocal::Local
    };
    Some(LocalTimeType::mk(
        offset(local.gmt_offset),
        local.is_dst,
        abbreviation,
        wall,
        ut_local,
        LString::new(identifier),
    ))
}

/// `Inhabited LocalTimeType`'s default (what `times[i]!` gives for an index out of range).
fn default_local_time_type() -> LocalTimeType {
    LocalTimeType::mk(
        offset(0),
        false,
        LString::new(""),
        StdWall::Wall,
        UTLocal::Ut,
        LString::new(""),
    )
}

/// `convertTZifV1 tz id`.
fn convert_v1(tz: &TzIfV1, id: &str) -> Result<ZoneRules, String> {
    let times: Vec<LocalTimeType> = (0..tz.header.typecnt as usize)
        .map(|i| {
            convert_local_time_type(i, tz, id)
                .ok_or_else(|| format!("cannot convert local time {i} of the file"))
        })
        .collect::<Result<_, _>>()?;
    let transitions: Vec<Transition> = (0..tz.transition_times.len())
        .map(|i| {
            let index = tz.transition_indices.get(i).copied().unwrap_or(0);
            let ltt = times
                .get(usize::from(index))
                .cloned()
                .unwrap_or_else(default_local_time_type);
            Transition::mk(unit_val(tz.transition_times[i]), ltt)
        })
        .collect();
    let initial =
        convert_local_time_type(0, tz, id).ok_or_else(|| format!("empty transitions for {id}"))?;
    Ok(ZoneRules::mk(
        initial,
        LArray::from_vec(transitions),
        LOption::none(),
    ))
}

/// `convertTZif tz id`: version 2's data when present, its footer's recurring rule extending the
/// transitions.
fn convert(
    v1: &TzIfV1,
    v2: &Option<(TzIfV1, Option<String>)>,
    id: &str,
) -> Result<ZoneRules, String> {
    let Some((v2, footer)) = v2 else {
        return convert_v1(v1, id);
    };
    let rules = convert_v1(v2, id)?;
    let Some(footer) = footer else {
        return Ok(rules);
    };
    let extended = v2.header.version == b'3';
    if footer.is_empty() {
        return Ok(rules);
    }
    match parse_posix_tz(footer, extended) {
        Ok(rule) => Ok(rules.with_transition_rule(LOption::some(rule))),
        Err(err) => Err(format!("failed to parse tzif footer: {err}")),
    }
}

// ----- POSIX TZ strings (src/Std/Time/Zoned/Database/PosixTz.lean), over
// `Std.Internal.Parsec.String` (byte offsets)

/// A string parser's answer.
type Ps<T> = Result<(usize, T), (usize, String)>;

fn next_char(s: &str, i: usize) -> Option<char> {
    s[i..].chars().next()
}

/// `pchar c` (an `attempt`).
fn pchar(s: &str, i: usize, c: char) -> Ps<char> {
    match next_char(s, i) {
        None => Err((i, EOF.into())),
        Some(got) if got == c => Ok((i + c.len_utf8(), c)),
        Some(_) => Err((i, format!("expected: '{c}'"))),
    }
}

/// `attempt p <|> q`, as Lean runs it: `q` when `p` fails (an `attempt` never consumes on failure).
fn attempt_or<T>(
    s: &str,
    i: usize,
    p: impl Fn(&str, usize) -> Ps<T>,
    q: impl Fn(&str, usize) -> Ps<T>,
) -> Ps<T> {
    match p(s, i) {
        Ok(r) => Ok(r),
        Err(_) => q(s, i),
    }
}

/// `digits`: at least one ASCII digit, as a natural number.
fn digits(s: &str, i: usize) -> Ps<u128> {
    let run = s[i..].bytes().take_while(u8::is_ascii_digit).count();
    if run == 0 {
        return match next_char(s, i) {
            None => Err((i, EOF.into())),
            Some(_) => Err((i, "digit expected".into())),
        };
    }
    let n = s[i..i + run].bytes().fold(0u128, |n, d| {
        n.saturating_mul(10).saturating_add(u128::from(d - b'0'))
    });
    Ok((i + run, n))
}

/// `manyChars p` for a predicate on characters.
fn many_chars(s: &str, i: usize, p: impl Fn(char) -> bool) -> (usize, String) {
    let taken: String = s[i..].chars().take_while(|&c| p(c)).collect();
    (i + taken.len(), taken)
}

/// `parseBoundedNat name extra` into `lo … hi`.
fn parse_bounded_nat(
    s: &str,
    i: usize,
    name: &str,
    lo: u128,
    hi: u128,
    extra: impl Fn(u128) -> bool,
) -> Ps<u128> {
    let (i, n) = digits(s, i)?;
    if !extra(n) || n < lo || n > hi {
        return Err((i, format!("{name} {n} out of range")));
    }
    Ok((i, n))
}

/// `posixParseSign`.
fn parse_sign(s: &str, i: usize) -> (usize, i128) {
    if let Ok((j, _)) = pchar(s, i, '-') {
        (j, -1)
    } else if let Ok((j, _)) = pchar(s, i, '+') {
        (j, 1)
    } else {
        (i, 1)
    }
}

/// `posixParseHMS maxHour`: `h[:mm[:ss]]` in seconds.
fn parse_hms(s: &str, i: usize, max_hour: u128) -> Ps<i128> {
    let (i, h) = digits(s, i)?;
    if h > max_hour {
        return Err((i, format!("hour {h} out of range 0-{max_hour}")));
    }
    if h > 167 {
        return Err((i, format!("hour {h} out of range 0-167")));
    }
    let part = |s: &str, i: usize, name: &'static str| -> (usize, u128) {
        let colon_then = |s: &str, i: usize| -> Ps<u128> {
            let (j, _) = pchar(s, i, ':')?;
            parse_bounded_nat(s, j, name, 0, 59, |_| true)
        };
        attempt_or(s, i, colon_then, |_, i| Ok((i, 0))).expect("the alternative succeeds")
    };
    let (i, m) = part(s, i, "minute");
    let (i, sec) = part(s, i, "second");
    Ok((i, (h * 3600 + m * 60 + sec) as i128))
}

/// `posixParseOffset`: the POSIX sign is west-positive.
fn parse_offset(s: &str, i: usize) -> Ps<i128> {
    let (i, sign) = parse_sign(s, i);
    let (i, secs) = parse_hms(s, i, 24)?;
    Ok((i, -sign * secs))
}

/// `posixParseName`: `<…>` (letters, digits, `+`, `-`) or ASCII letters.
fn parse_name(s: &str, i: usize) -> Ps<String> {
    if next_char(s, i) == Some('<') {
        let (j, name) = many_chars(s, i + 1, |c| {
            c.is_ascii_alphanumeric() || c == '+' || c == '-'
        });
        let (j, _) = pchar(s, j, '>')?;
        Ok((j, name))
    } else {
        Ok(many_chars(s, i, |c| c.is_ascii_alphabetic()))
    }
}

/// `posixParseMwdSpec`: `Mm.w.d`.
fn parse_mwd(s: &str, i: usize) -> Ps<TransitionSpec> {
    let (i, _) = pchar(s, i, 'M')?;
    let (i, month) = parse_bounded_nat(s, i, "month", 1, 12, |_| true)?;
    let (i, _) = pchar(s, i, '.')?;
    let (i, week) = parse_bounded_nat(s, i, "week", 1, 5, |w| w <= 5)?;
    let (i, _) = pchar(s, i, '.')?;
    let (i, d) = digits(s, i)?;
    if d > 6 {
        return Err((i, format!("day {d} out of range 0-6")));
    }
    // Sunday is 0 in POSIX, 7 as a `Weekday.Ordinal`
    let day = if d == 0 { 7 } else { d };
    Ok((
        i,
        TransitionSpec::mwd(
            int_obj(month as i128),
            int_obj(week as i128),
            int_obj(day as i128),
        ),
    ))
}

/// `posixParseSpec`: `Mm.w.d`, `Jn` (1 … 365) or `n` (0 … 365).
fn parse_spec(s: &str, i: usize) -> Ps<TransitionSpec> {
    let julian = |s: &str, i: usize| -> Ps<TransitionSpec> {
        let (i, _) = pchar(s, i, 'J')?;
        let (i, day) = parse_bounded_nat(s, i, "Julian day", 1, 365, |_| true)?;
        Ok((i, TransitionSpec::julian(int_obj(day as i128))))
    };
    let julian0 = |s: &str, i: usize| -> Ps<TransitionSpec> {
        let (i, day) = parse_bounded_nat(s, i, "day", 0, 365, |_| true)?;
        Ok((i, TransitionSpec::julian0(int_obj(day as i128))))
    };
    attempt_or(s, i, parse_mwd, |s, i| attempt_or(s, i, julian, julian0))
}

/// `posixParseRule extended`: a spec, then `/[±]h[:mm[:ss]]` (02:00 by default).
fn parse_rule(s: &str, i: usize, extended: bool) -> Ps<TransitionRule> {
    let (i, spec) = parse_spec(s, i)?;
    let time = |s: &str, i: usize| -> Ps<i128> {
        let (i, _) = pchar(s, i, '/')?;
        let (i, sign) = parse_sign(s, i);
        let (i, t) = parse_hms(s, i, if extended { 167 } else { 24 })?;
        Ok((i, sign * t))
    };
    let (i, time) = attempt_or(s, i, time, |_, i| Ok((i, 7200)))?;
    Ok((i, TransitionRule::mk(spec, unit_val(time))))
}

/// `parsePosixTz s extended`, run (`Parser.run`: trailing input is left unread).
pub(crate) fn parse_posix_tz(s: &str, extended: bool) -> Result<RecurringRule, String> {
    let p = |s: &str| -> Ps<RecurringRule> {
        let (i, std_name) = parse_name(s, 0)?;
        if std_name.is_empty() {
            return Err((i, "empty timezone name".into()));
        }
        let (i, std_offset) = parse_offset(s, i)?;
        let rule = |dst: LOption<DaylightSavingRule>| {
            RecurringRule::mk(LString::new(&std_name), offset(std_offset), dst)
        };
        if i == s.len() {
            return Ok((i, rule(LOption::none())));
        }
        let (i, dst_name) = parse_name(s, i)?;
        if dst_name.is_empty() {
            return Ok((i, rule(LOption::none())));
        }
        // `posixParseDstOffset`: an explicit offset, else an hour ahead of standard time
        let (i, dst_offset) = match next_char(s, i) {
            Some(c) if c.is_ascii_digit() || c == '+' || c == '-' => parse_offset(s, i)?,
            _ => (i, std_offset + 3600),
        };
        let dst = |start: LOption<TransitionRule>, end: LOption<TransitionRule>| {
            DaylightSavingRule::mk(LString::new(&dst_name), offset(dst_offset), start, end)
        };
        if next_char(s, i) != Some(',') {
            return Ok((
                i,
                rule(LOption::some(dst(LOption::none(), LOption::none()))),
            ));
        }
        let (i, start) = parse_rule(s, i + 1, extended)?;
        let (i, _) = pchar(s, i, ',')?;
        let (i, end) = parse_rule(s, i, extended)?;
        Ok((
            i,
            rule(LOption::some(dst(LOption::some(start), LOption::some(end)))),
        ))
    };
    p(s).map(|(_, r)| r)
        .map_err(|(at, msg)| format!("offset {at}: {msg}"))
}

// ----- the TZdb database (src/Std/Time/Zoned/Database/TZdb.lean)

/// `TZdb.default`'s zoneinfo directories.
const ZONES_PATHS: [&str; 4] = [
    "/usr/share/zoneinfo",
    "/share/zoneinfo",
    "/etc/zoneinfo",
    "/usr/share/lib/zoneinfo",
];

fn path(p: &str) -> FilePath {
    FilePath::mk(LString::new(p))
}

/// `System.FilePath.pathExists p`: whether its metadata can be read (symbolic links followed).
fn path_exists(p: &FilePath) -> bool {
    lean_types::externs::init::system::io::metadata(p).is_ok()
}

fn join(base: &str, rel: &str) -> FilePath {
    crate::system::init::system::file_path::join(path(base), path(rel))
}

fn get_env(name: &str) -> Option<String> {
    lean_types::externs::init::system::io::get_env(&LString::new(name))
        .get()
        .map(|s| s.as_str().to_string())
}

/// `TZdb.resolveZonesPaths db` for `TZdb.default`.
fn resolve_zones_paths() -> Vec<String> {
    resolve_zones_paths_of(ZONES_PATHS.iter().map(|p| p.to_string()).collect())
}

/// `TZdb.resolveZonesPaths db` (`paths`: its `zonesPaths`): `TZDIR` first when it is set and exists.
fn resolve_zones_paths_of(mut paths: Vec<String>) -> Vec<String> {
    if let Some(d) = get_env("TZDIR")
        && !d.is_empty()
        && path_exists(&path(&d))
    {
        paths.insert(0, d);
    }
    paths
}

/// `TZdb.findInPaths searchPaths rel`.
fn find_in_paths(search_paths: &[String], rel: &str) -> Option<FilePath> {
    search_paths
        .iter()
        .map(|base| join(base, rel))
        .find(path_exists)
}

/// `TZdb.resolveLocalPath zonesPaths`: `TZ` (`:path` or a zone id) looked up in the zoneinfo
/// directories, else `/etc/localtime`.
fn resolve_local_path(zones_paths: &[String]) -> IoResult<FilePath> {
    let Some(tz) = get_env("TZ") else {
        return Ok(path("/etc/localtime"));
    };
    // `parseTZValue`
    if let Some(p) = tz.strip_prefix(':') {
        if p.is_empty() {
            return Ok(path("/etc/localtime"));
        }
        if p.starts_with('/') {
            return Ok(path(p));
        }
        return find_in_paths(zones_paths, p).ok_or_else(|| {
            user_error(&format!(
                "TZ='{tz}': path '{p}' not found in any zoneinfo directory"
            ))
        });
    }
    if tz.is_empty() {
        return Ok(path("/etc/localtime"));
    }
    find_in_paths(zones_paths, &tz).ok_or_else(|| {
        user_error(&format!(
            "TZ='{tz}': timezone not found in any zoneinfo directory"
        ))
    })
}

/// `TZdb.idFromPath path`: the last component, preceded by the one before it unless that is
/// `zoneinfo` (`America/New_York`, `UTC`).
fn id_from_path(p: &FilePath) -> String {
    let s = p.to_string();
    // `path.components` (Unix: `normalize` keeps the path, split at `/`)
    let res: Vec<&str> = s.as_str().split('/').collect();
    let last = res[res.len() - 1];
    // `res[res.size - 2]?`: natural-number subtraction
    let last1 = res[res.len().saturating_sub(2)];
    let trim = |s: &str| {
        s.trim_matches(|c: char| c.is_ascii_whitespace())
            .to_string()
    };
    if last1 == "zoneinfo" {
        trim(last)
    } else {
        format!("{}/{}", trim(last1), trim(last))
    }
}

/// `TZdb.parseTZIfFromDisk path id`.
fn parse_tzif_from_disk(p: &FilePath, id: &str) -> IoResult<ZoneRules> {
    let Ok(binary) = crate::system::init::system::io::read_bin_file(p) else {
        return Err(user_error(&format!(
            "unable to locate {id} in the local timezone database at '{}'",
            p.to_string().as_str()
        )));
    };
    let bytes = lean_obj::LByteArray::cast_ref(binary.as_obj());
    let (v1, v2) = parse_tzif(bytes.as_slice()).map_err(|e| user_error(&e))?;
    convert(&v1, &v2, id).map_err(|e| user_error(&e))
}

/// `TZdb.localRules path`: the rules of the zone file `path`, named after the file it resolves to.
fn local_rules(p: &FilePath) -> IoResult<ZoneRules> {
    let real = lean_types::externs::init::system::io::real_path(p.clone())?;
    let id = id_from_path(&real);
    parse_tzif_from_disk(p, &id)
}

/// `TZdb.getLocalZoneRules db`.
fn tzdb_local_zone_rules() -> IoResult<ZoneRules> {
    let p = resolve_local_path(&resolve_zones_paths())?;
    local_rules(&p)
}

/// A `TZdb`'s `zonesPaths` (the structure is its one field).
fn zones_paths(db: &Obj) -> Vec<String> {
    LArray::<FilePath>::cast_ref(db)
        .iter()
        .map(|p| p.to_string().as_str().to_string())
        .collect()
}

/// `Std.Time.Database.TZdb.getLocalZoneRules db` (IO): `TZ` and `TZDIR` read again, as in
/// `Database.defaultGetLocalZoneRules`, over `db`'s zoneinfo directories.
#[lean_obj::lean_export("Std.Time.Database.TZdb.getLocalZoneRules", io, boxed)]
pub fn tzdb_get_local_zone_rules(
    db: lean_types::lean_std::time::zoned::database::t_zdb::TZdb,
) -> IoResult<ZoneRules> {
    let p = resolve_local_path(&resolve_zones_paths_of(zones_paths(db.as_obj())))?;
    local_rules(&p)
}

/// `Std.Time.Database.TZdb.getZoneRules db id` (IO): the rules of `id` in the first zoneinfo
/// directory that has it (`readRulesFromDisk`).
#[lean_obj::lean_export("Std.Time.Database.TZdb.getZoneRules", io, boxed)]
pub fn tzdb_get_zone_rules(
    db: lean_types::lean_std::time::zoned::database::t_zdb::TZdb,
    id: LString,
) -> IoResult<ZoneRules> {
    for base in resolve_zones_paths_of(zones_paths(db.as_obj())) {
        let p = join(&base, id.as_str());
        if path_exists(&p) {
            return parse_tzif_from_disk(&p, id.as_str());
        }
    }
    Err(user_error(&format!(
        "cannot find {} in the local timezone database",
        id.as_str()
    )))
}

// ----- the Windows database (src/Std/Time/Zoned/Database/Windows.lean)

lean_obj::import! {
    /// `Windows.getLocalTimeZoneIdentifierAt`.
    fn windows_local_id_at(tm: u64) -> Result<LString, Error> = "lean_get_windows_local_timezone_id_at";
    /// `Windows.getNextTransition id tm default`.
    fn windows_next_transition(id: &LString, tm: u64, default: u8) -> Result<LOption<lean_types::Prod<Obj, TimeZone>>, Error> = "lean_windows_get_next_transition";
}

/// `Windows.getZoneRules id`: the transitions ICU reports from 1901 on, up to the year 3000.
fn windows_zone_rules(id: &LString) -> IoResult<ZoneRules> {
    use lean_types::ProdApi as _;
    let mut start: i64 = -2_147_483_648;
    let mut transitions = Vec::new();
    let initial = match windows_next_transition(id, start as u64, 1)?.get() {
        Some(res) => super::zoned::windows_to_local_time(res.snd()),
        None => return Err(user_error("cannot find first transition in zone rules")),
    };
    while let Some(res) = windows_next_transition(id, start as u64, 0)?.get() {
        transitions.push(Transition::mk(
            unit_val(i128::from(start)),
            super::zoned::windows_to_local_time(res.snd()),
        ));
        let next = lean_obj::ffi::FromBoxed::from_boxed(res.fst().clone());
        let next: u64 = next;
        let next = next as i64;
        if next <= start || next >= 32_503_690_800 {
            break;
        }
        start = next;
    }
    Ok(ZoneRules::mk(
        initial,
        LArray::from_vec(transitions),
        LOption::none(),
    ))
}

/// `Database.defaultGetLocalZoneRules`: Windows' ICU database there, else the TZdb files.
pub(crate) fn default_get_local_zone_rules() -> IoResult<ZoneRules> {
    if cfg!(windows) {
        let id = windows_local_id_at(-2_147_483_648i64 as u64)?;
        windows_zone_rules(&id)
    } else {
        tzdb_local_zone_rules()
    }
}

// ----- the local time type in effect (src/Std/Time/Zoned/ZoneRules.lean)

/// `Transition.findTransitionIndexForTimestamp transitions timestamp`: the last transition at or
/// before the second `value`, if any.
fn find_transition_index(transitions: &LArray<Transition>, value: i128) -> Option<usize> {
    match transitions
        .iter()
        .position(|t| int_of(t.time().as_obj()) > value)
    {
        Some(0) => None,
        Some(i) => Some(i - 1),
        None => transitions.len().checked_sub(1),
    }
}

/// `TimeZone.mk offset name abbreviation isDST`.
fn time_zone(offset_s: i128, name: &LString, abbreviation: &LString, is_dst: bool) -> TimeZone {
    TimeZone::mk(offset(offset_s), name.clone(), abbreviation.clone(), is_dst)
}

/// `RecurringRule.timezoneAt rule secs` (at the timestamp's second `secs`): daylight saving time
/// between its start and end of the timestamp's year (the interval wrapping across the new year in
/// the southern hemisphere), standard time otherwise.
fn recurring_timezone_at(rule: &RecurringRule, secs: i128) -> TimeZone {
    use lean_types::lean_std::time::zoned::recurring_rule::DaylightSavingRuleApi as _;
    let std_tz = time_zone(
        int_of(rule.std_offset().as_obj()),
        rule.std_name(),
        rule.std_name(),
        false,
    );
    let Some(dst) = rule.dst().get() else {
        return std_tz;
    };
    let dst_tz = time_zone(int_of(dst.offset().as_obj()), dst.name(), dst.name(), true);
    let (Some(start), Some(end)) = (dst.start().get(), dst.end_().get()) else {
        return std_tz;
    };
    // `PlainDate.ofEpochDay (Day.Offset.ofSeconds secs)`'s year (`ediv`)
    let (year, _, _) = super::calendar::civil_from_days(secs.div_euclid(86_400));
    let year = Int::cast_ref(&super::date_time::int_obj(year)).clone();
    let at = |r: &TransitionRule, wall: &Offset| {
        int_of(super::zoned::transition_utc_seconds(r.clone(), year.clone(), wall).as_obj())
    };
    let dst_start = at(start, rule.std_offset());
    let dst_end = at(end, dst.offset());
    let in_dst = if dst_start <= dst_end {
        dst_start <= secs && secs < dst_end
    } else {
        secs < dst_end || dst_start <= secs
    };
    if in_dst { dst_tz } else { std_tz }
}

/// `ltt` with the recurring rule's zone at `secs` (`{ ltt with gmtOffset, isDst, abbreviation,
/// identifier }`).
fn with_rule_zone(ltt: &LocalTimeType, rule: &RecurringRule, secs: i128) -> LocalTimeType {
    let tz = recurring_timezone_at(rule, secs);
    LocalTimeType::mk(
        tz.offset().clone(),
        tz.is_dst(),
        tz.abbreviation().clone(),
        ltt.wall(),
        ltt.ut_local(),
        tz.name().clone(),
    )
}

/// `ZoneRules.findLocalTimeTypeForTimestamp zr timestamp` (at the timestamp's second `secs`): the
/// last transition's local time type at or before it; past the last transition, the footer's
/// recurring rule when there is one; before the first, the initial local time type.
pub(crate) fn local_time_type_at(zr: &ZoneRules, secs: i128) -> LocalTimeType {
    let transitions = zr.transitions();
    let Some(last) = find_transition_index(transitions, secs) else {
        return zr.initial_local_time_type().clone();
    };
    let t = &transitions.as_slice()[last];
    match zr.transition_rule().get() {
        Some(rule) if last + 1 == transitions.len() => {
            with_rule_zone(t.local_time_type(), rule, secs)
        }
        _ => t.local_time_type().clone(),
    }
}

/// `ZoneRules.findLocalTimeTypeForWallTime zr wallTime` (at the wall time's nanosecond
/// `wall_nanos`): each transition compared in the local time of the offset before it.
pub(crate) fn local_time_type_at_wall(zr: &ZoneRules, wall_nanos: i128) -> LocalTimeType {
    let mut ltt = zr.initial_local_time_type().clone();
    for t in zr.transitions().iter() {
        // `t.timestamp.toWallTime ltt.gmtOffset`
        let local = (int_of(t.time().as_obj()) + int_of(ltt.gmt_offset().as_obj())) * 1_000_000_000;
        if wall_nanos < local {
            return ltt;
        }
        ltt = t.local_time_type().clone();
    }
    if let Some(rule) = zr.transition_rule().get() {
        // `wallTime.toTimestamp ltt.gmtOffset`'s second
        let utc = wall_nanos - int_of(ltt.gmt_offset().as_obj()) * 1_000_000_000;
        return with_rule_zone(&ltt, rule, utc / 1_000_000_000);
    }
    ltt
}

/// `LocalTimeType.getTimeZone time`.
pub(crate) fn get_time_zone(ltt: &LocalTimeType) -> TimeZone {
    TimeZone::mk(
        ltt.gmt_offset().clone(),
        ltt.identifier().clone(),
        ltt.abbreviation().clone(),
        ltt.is_dst(),
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A TZif file of `version` (`b'2'` or `b'3'`): two local time types (PST, PDT), two
    /// transitions (2024-03-10T10:00Z to PDT, 2024-11-03T09:00Z to PST), the footer `footer`.
    fn tzif(version: u8, footer: &str) -> Vec<u8> {
        let times: [i64; 2] = [1_710_064_800, 1_730_624_400];
        let block = |wide: bool| {
            let mut b = Vec::new();
            b.extend_from_slice(b"TZif");
            b.push(version);
            b.extend_from_slice(&[0; 15]);
            // isutcnt, isstdcnt, leapcnt, timecnt, typecnt, charcnt
            for n in [2u32, 2, 0, 2, 2, 8] {
                b.extend_from_slice(&n.to_be_bytes());
            }
            for t in times {
                if wide {
                    b.extend_from_slice(&t.to_be_bytes());
                } else {
                    b.extend_from_slice(&(t as i32).to_be_bytes());
                }
            }
            b.extend_from_slice(&[1, 0]);
            // PST -8h at abbreviation 0, PDT -7h (DST) at 4
            b.extend_from_slice(&(-28_800i32).to_be_bytes());
            b.extend_from_slice(&[0, 0]);
            b.extend_from_slice(&(-25_200i32).to_be_bytes());
            b.extend_from_slice(&[1, 4]);
            b.extend_from_slice(b"PST\0PDT\0");
            b.extend_from_slice(&[0, 0, 0, 0]);
            b
        };
        let mut out = block(false);
        out.extend(block(true));
        out.push(b'\n');
        out.extend_from_slice(footer.as_bytes());
        out.push(b'\n');
        out
    }

    fn rules(bin: &[u8], id: &str) -> Result<ZoneRules, String> {
        let (v1, v2) = parse_tzif(bin)?;
        convert(&v1, &v2, id)
    }

    fn at(zr: &ZoneRules, secs: i128) -> (i128, bool, String, String) {
        let ltt = local_time_type_at(zr, secs);
        (
            int_of(ltt.gmt_offset().as_obj()),
            ltt.is_dst(),
            ltt.abbreviation().as_str().to_string(),
            ltt.identifier().as_str().to_string(),
        )
    }

    /// spec 002 FR29: a TZif file's transitions (Zoned/Database/TzIf.lean, Basic.lean), and past
    /// the last one its footer's POSIX rule (ZoneRules.lean `findLocalTimeTypeForTimestamp`): before
    /// the first transition the initial local time type, then each transition's, then the rule's
    /// zone of the year.
    #[test]
    fn tzif_files_convert_to_zone_rules() {
        let zr = rules(&tzif(b'2', "PST8PDT,M3.2.0,M11.1.0"), "America/Los_Angeles").unwrap();
        let id = "America/Los_Angeles".to_string();
        assert_eq!(at(&zr, 0), (-28_800, false, "PST".into(), id.clone()));
        // 2024-07-01: the first transition's PDT
        assert_eq!(
            at(&zr, 1_719_792_000),
            (-25_200, true, "PDT".into(), id.clone())
        );
        // 2024-12-16: past the last transition, the footer's rule: standard time, named by it
        assert_eq!(
            at(&zr, 1_734_318_000),
            (-28_800, false, "PST".into(), "PST".into())
        );
        // 2100-07-01: the footer's daylight saving time
        assert_eq!(
            at(&zr, 4_118_054_400),
            (-25_200, true, "PDT".into(), "PDT".into())
        );
        // a footer that is no POSIX rule is the conversion's error
        assert_eq!(
            rules(&tzif(b'2', "8PST"), "X").unwrap_err(),
            "failed to parse tzif footer: offset 0: empty timezone name"
        );
        // a truncated file is the parser's error, at its offset
        assert_eq!(
            rules(&tzif(b'2', "PST8PDT")[..30], "X").unwrap_err(),
            "offset 28: unexpected end of input"
        );
        assert_eq!(
            rules(b"TZjf", "X").unwrap_err(),
            "offset 2: expected byte 105, got 106"
        );
    }

    /// spec 002 FR29: POSIX TZ strings as PosixTz.lean parses them: names plain or quoted, offsets
    /// west-positive with optional minutes and seconds, the DST offset an hour ahead by default,
    /// rules in the three forms with their times (02:00 by default, signed up to 167 hours in
    /// version 3), and the errors at their offsets.
    #[test]
    fn posix_tz_strings_parse_as_lean_parses_them() {
        use lean_types::lean_std::time::zoned::recurring_rule::TransitionSpecView;
        let ok = |s: &str, ext: bool| parse_posix_tz(s, ext).unwrap();
        let std_only = ok("<+0530>-5:30", false);
        assert_eq!(std_only.std_name().as_str(), "+0530");
        assert_eq!(int_of(std_only.std_offset().as_obj()), 19_800);
        assert!(std_only.dst().get().is_none());
        let r = ok("CET-1CEST,M3.5.0,M10.5.0/3", false);
        assert_eq!(int_of(r.std_offset().as_obj()), 3600);
        let dst = r.dst().get().unwrap().clone();
        assert_eq!(dst.name().as_str(), "CEST");
        assert_eq!(int_of(dst.offset().as_obj()), 7200);
        let start = dst.start().get().unwrap().clone();
        match start.spec().view() {
            TransitionSpecView::Mwd { month, week, day } => {
                assert_eq!((int_of(month), int_of(week), int_of(day)), (3, 5, 7));
            }
            _ => panic!("an Mm.w.d rule"),
        }
        assert_eq!(int_of(start.time().as_obj()), 7200);
        assert_eq!(int_of(dst.end_().get().unwrap().time().as_obj()), 10_800);
        let julian = ok("EST5EDT,J60/-1,300", true);
        let dst = julian.dst().get().unwrap().clone();
        assert!(matches!(
            dst.start().get().unwrap().spec().view(),
            TransitionSpecView::Julian { .. }
        ));
        assert_eq!(int_of(dst.start().get().unwrap().time().as_obj()), -3600);
        assert!(matches!(
            dst.end_().get().unwrap().spec().view(),
            TransitionSpecView::Julian0 { .. }
        ));
        // an `Mm.w.d` rule out of range is tried as the other forms (`attempt`), which fail at its `M`
        assert_eq!(
            parse_posix_tz("EST5EDT,M13.1.0,M11.1.0", false).unwrap_err(),
            "offset 8: digit expected"
        );
        assert_eq!(
            parse_posix_tz("EST5EDT,M3.2.7,M11.1.0", false).unwrap_err(),
            "offset 8: digit expected"
        );
        // a minute out of range leaves `1` the whole time (`attempt`), and the comma is missing there
        assert_eq!(
            parse_posix_tz("EST5EDT,M3.2.0/1:99,M11.1.0", false).unwrap_err(),
            "offset 16: expected: ','"
        );
        assert_eq!(
            parse_posix_tz("X25", false).unwrap_err(),
            "offset 3: hour 25 out of range 0-24"
        );
        assert_eq!(
            parse_posix_tz("<ABC", false).unwrap_err(),
            "offset 4: unexpected end of input"
        );
    }

    /// spec 002 FR29: `TZdb.idFromPath`: the zone's directory and file, or the file alone under
    /// `zoneinfo`.
    #[test]
    fn zone_ids_come_from_their_paths() {
        assert_eq!(
            id_from_path(&path("/usr/share/zoneinfo/America/New_York")),
            "America/New_York"
        );
        assert_eq!(id_from_path(&path("/usr/share/zoneinfo/UTC")), "UTC");
    }
}

/// `instance : Std.Time.Database WindowsDb`'s `getZoneRules _ id := Windows.getZoneRules id`
/// (Zoned/Database/Windows.lean; `WindowsDb.inst._lam_0`). A `WindowsDb` has no fields, so it
/// is the scalar argument; the identifier is the other.
#[lean_obj::lean_export("Std.Time.Database.WindowsDb.inst._lam_0", world, boxed)]
pub fn windows_db_inst_lam_0(a: Obj, b: &Obj) -> Obj {
    let id = if a.is_scalar() { b.clone() } else { a };
    lean_obj::closure::est_out(
        windows_zone_rules(LString::cast_ref(&id))
            .map(lean_obj::Value::into_obj)
            .map_err(lean_obj::Value::into_obj),
    )
}

/// `instance : Std.Time.Database WindowsDb`'s `getLocalZoneRules _ := Windows.getZoneRules =<<
/// Windows.getLocalTimeZoneIdentifierAt (-2147483648)` (`WindowsDb.inst._lam_1`).
#[lean_obj::lean_export("Std.Time.Database.WindowsDb.inst._lam_1", world, boxed)]
pub fn windows_db_inst_lam_1(_db: Obj) -> Obj {
    let r = windows_local_id_at((-2_147_483_648i64) as u64).and_then(|id| windows_zone_rules(&id));
    lean_obj::closure::est_out(
        r.map(lean_obj::Value::into_obj)
            .map_err(lean_obj::Value::into_obj),
    )
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj, s};
    lean_obj::import! {
        fn f_lean_int64_neg(a0: u64) -> u64 = "lean_int64_neg";
        pap fn p_l_std_time_database_tzdb_getlocalzonerules_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Database_TZdb_getLocalZoneRules___boxed" / 2;
        pap fn p_l_std_time_database_tzdb_getzonerules_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Database_TZdb_getZoneRules___boxed" / 3;
        pap fn p_l_std_time_database_windowsdb_inst_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Database_WindowsDb_inst___lam__0___boxed" / 3;
        pap fn p_l_std_time_database_windowsdb_inst_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Database_WindowsDb_inst___lam__1___boxed" / 2;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Database.TZdb.default", module = "Std.Time.Zoned.Database.TZdb")] pub c_l_std_time_database_tzdb_default "Std.Time.Database.TZdb.default" = {
        let v6999_x_1 = s("/usr/share/lib/zoneinfo");
        let v6999_x_2 = s("/etc/zoneinfo");
        let v6999_x_3 = s("/share/zoneinfo");
        let v6999_x_4 = s("/usr/share/zoneinfo");
        let _x_5 = nat(4);
        let v6999_x_6 = obj(lean_obj::LArray::<lean_obj::Obj>::new());
        let v6999_x_7 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v6999_x_6.clone()).push(v6999_x_4.clone()));
        let v6999_x_8 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v6999_x_7.clone()).push(v6999_x_3.clone()));
        let v6999_x_9 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v6999_x_8.clone()).push(v6999_x_2.clone()));
        obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v6999_x_9.clone()).push(v6999_x_1.clone()))
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Database.TZdb.inst", module = "Std.Time.Zoned.Database.TZdb")] pub c_l_std_time_database_tzdb_inst "Std.Time.Database.TZdb.inst" = {
        let v7002_x_1 = obj(p_l_std_time_database_tzdb_getlocalzonerules_boxed_0());
        let v7002_x_2 = obj(p_l_std_time_database_tzdb_getzonerules_boxed_0());
        ctor(0, [v7002_x_2.clone(), v7002_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Database.Windows.getZoneRules._closed_5._boxed_const_1", module = "Std.Time.Zoned.Database.Windows")] pub c_l_std_time_database_windows_getzonerules_closed_5_boxed_const_1 "Std.Time.Database.Windows.getZoneRules._closed_5._boxed_const_1" = {
        let v7003_x_1 = nat(2147483648);
        let v7004_x_1 = ({ let n = <lean_obj::Nat as lean_obj::Value>::cast_ref(&v7003_x_1); n.to_u64().unwrap_or_else(|| n.limbs().map_or(0, |l| l[0])) }) as u64;
        let x_1 = f_lean_int64_neg(v7004_x_1);
        lean_obj::ffi::IntoBoxed::into_boxed(x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Database.WindowsDb.default", module = "Std.Time.Zoned.Database.Windows")] pub c_l_std_time_database_windowsdb_default "Std.Time.Database.WindowsDb.default" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Database.WindowsDb.inst", module = "Std.Time.Zoned.Database.Windows")] pub c_l_std_time_database_windowsdb_inst "Std.Time.Database.WindowsDb.inst" = {
        let v7007_x_1 = obj(p_l_std_time_database_windowsdb_inst_lam_1_boxed_0());
        let v7007_x_2 = obj(p_l_std_time_database_windowsdb_inst_lam_0_boxed_0());
        ctor(0, [v7007_x_2.clone(), v7007_x_1.clone()], 0).finish()
    } }
}
