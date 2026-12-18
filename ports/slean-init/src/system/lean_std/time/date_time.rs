//! Std.Time's date-times in a zone (src/Std/Time/DateTime.lean, Zoned.lean) and civil date-times
//! of wall times (src/Std/Time/DateTime/PlainDateTime.lean, Time/PlainTime.lean,
//! Zoned/TimeZone.lean).

use lean_obj::{Int, LThunk, Obj, Value as _};
use lean_types::init::system::io_error::Error;
use lean_types::lean_std::time::date::plain_date::{PlainDate, PlainDateApi as _};
use lean_types::lean_std::time::date_time::plain_date_time::{
    PlainDateTime, PlainDateTimeApi as _,
};
use lean_types::lean_std::time::date_time::timestamp::Timestamp;
use lean_types::lean_std::time::date_time::{DateTime, DateTimeApi as _};
use lean_types::lean_std::time::time::plain_time::{PlainTime, PlainTimeApi as _};
use lean_types::lean_std::time::zoned::time_zone::{TimeZone, TimeZoneApi as _};
use lean_types::lean_std::time::zoned::zone_rules::{
    LocalTimeType, LocalTimeTypeApi as _, StdWall, UTLocal, ZoneRules, ZoneRulesApi as _,
};

use super::zone_db;

type IoResult<T> = Result<T, Error>;

lean_obj::import! {
    /// `Timestamp.now`.
    fn timestamp_now() -> Result<Timestamp, Error> = "lean_get_current_time";
}

const NANOS: i128 = 1_000_000_000;

fn int_of(o: &Obj) -> i128 {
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

/// A `Duration` (a timestamp's or a wall time's value: `second`, `nano`) in nanoseconds.
fn duration_nanos(d: &Obj) -> i128 {
    let c = d.ctor().expect("a Duration");
    int_of(c.field(0)) * NANOS + int_of(c.field(1))
}

/// A `Duration`'s `second`.
fn duration_seconds(d: &Obj) -> i128 {
    int_of(d.ctor().expect("a Duration").field(0))
}

/// `Duration.ofNanoseconds n` (`tdiv`, `tmod`: the second and the nanosecond share a sign).
fn duration_of_nanos(n: i128) -> Obj {
    super::duration::of_nanoseconds_int(Int::cast_ref(&int_obj(n)).clone()).into_obj()
}

/// `PlainTime.ofNanoseconds nanos`.
pub(crate) fn plain_time_of_nanos(nanos: i128) -> PlainTime {
    let total = nanos.div_euclid(NANOS);
    let hours = total.div_euclid(3600).rem_euclid(24);
    let minutes = total.rem_euclid(3600).div_euclid(60);
    let seconds = total.rem_euclid(60);
    PlainTime::mk(
        int_obj(hours),
        int_obj(minutes),
        int_obj(seconds),
        int_obj(nanos.rem_euclid(NANOS)),
    )
}

/// `Month.Ordinal.days leap month`: February by the leap year, the others from the table (as Lean
/// indexes it: `(month - 1).toFin`).
pub(crate) fn month_days(leap: bool, month: i128) -> i128 {
    const SIZES: [i128; 12] = [31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31];
    if month == 2 {
        if leap { 29 } else { 28 }
    } else {
        SIZES[usize::try_from(month - 1).unwrap_or(0).min(11)]
    }
}

pub(crate) fn is_leap(year: i128) -> bool {
    year.rem_euclid(4) == 0 && (year.rem_euclid(100) != 0 || year.rem_euclid(400) == 0)
}

/// `PlainDateTime.ofWallTime stamp` (at the wall time's nanosecond `nanos`), as Lean computes it
/// (days from 2000-03-01 split into 400-, 100- and 4-year cycles).
pub(crate) fn plain_date_time_of_wall(nanos: i128) -> PlainDateTime {
    const LEAP_YEAR_EPOCH: i128 = 11017;
    const DAYS_PER_400Y: i128 = 365 * 400 + 97;
    const DAYS_PER_100Y: i128 = 365 * 100 + 24;
    const DAYS_PER_4Y: i128 = 365 * 4 + 1;
    // `nanos.toSeconds` and `Bounded.LE.byMod`: `tdiv`, `tmod`
    let mut secs = nanos / NANOS;
    if nanos % NANOS < 0 {
        secs -= 1;
    }
    // `secs.toDays` (`tdiv`) and the seconds of the day (`tmod`)
    let raw_days = secs / 86_400 - LEAP_YEAR_EPOCH;
    let rem = secs % 86_400;
    let (rem_secs, days) = if rem <= -1 {
        (rem + 86_400, raw_days - 1)
    } else {
        (rem, raw_days)
    };
    // Int's `/` and `%`: `ediv`, `emod`
    let q400 = days.div_euclid(DAYS_PER_400Y);
    let mut rem_days = days.rem_euclid(DAYS_PER_400Y);
    let mut c100 = rem_days / DAYS_PER_100Y;
    if c100 == 4 {
        c100 -= 1;
    }
    rem_days -= c100 * DAYS_PER_100Y;
    let mut q4 = rem_days / DAYS_PER_4Y;
    if q4 == 25 {
        q4 -= 1;
    }
    rem_days -= q4 * DAYS_PER_4Y;
    let mut rem_years = rem_days / 365;
    if rem_years == 4 {
        rem_years -= 1;
    }
    rem_days -= rem_years * 365;
    let mut year = 2000 + rem_years + 4 * q4 + 100 * c100 + 400 * q400;
    // months from March
    let mut mon = 0;
    for len in [31, 30, 31, 30, 31, 31, 30, 31, 30, 31, 31, 29] {
        mon += 1;
        if rem_days < len {
            break;
        }
        rem_days -= len;
    }
    let mday = rem_days.max(0) % 31;
    let month = if mon > 10 {
        year += 1;
        mon - 10
    } else {
        mon + 2
    };
    // `PlainDate.ofYearMonthDayClip`
    let day = (mday + 1).min(month_days(is_leap(year), month));
    let date = PlainDate::mk(
        Int::cast_ref(&int_obj(year)).clone(),
        int_obj(month),
        int_obj(day),
    );
    let time = PlainTime::mk(
        int_obj(rem_secs.div_euclid(3600)),
        int_obj(rem_secs.div_euclid(60).rem_euclid(60)),
        int_obj(rem_secs.rem_euclid(60)),
        int_obj(nanos.rem_euclid(NANOS)),
    );
    PlainDateTime::mk(date, time)
}

/// `PlainDateTime.toWallTime dt`, in nanoseconds.
pub(crate) fn plain_date_time_to_wall(dt: &PlainDateTime) -> i128 {
    let (date, time) = (dt.date(), dt.time());
    let days = super::format::to_epoch_day(
        date.year().to_i64().unwrap_or(0),
        int_of(date.month()) as i64,
        int_of(date.day()) as i64,
    );
    let secs = i128::from(days) * 86_400
        + int_of(time.hour()) * 3600
        + int_of(time.minute()) * 60
        + int_of(time.second());
    secs * NANOS + int_of(time.nanosecond())
}

/// `DateTime.mk` with its date-time already computed (`Thunk.pure`: no closure an import image
/// could not hold).
fn date_time(pdt: PlainDateTime, tm: Timestamp, rules: ZoneRules, tz: TimeZone) -> DateTime {
    DateTime::mk(
        lean_types::Thunk::from_obj(LThunk::pure(pdt).into_obj()),
        tm,
        rules,
        tz,
    )
}

/// `Std.Time.DateTime.ofTimestamp tm rules`: the zone in effect at `tm`, and the civil date-time
/// of `tm` in it.
#[lean_obj::lean_export("Std.Time.DateTime.ofTimestamp")]
pub fn of_timestamp(tm: Timestamp, rules: ZoneRules) -> DateTime {
    let secs = duration_seconds(tm.as_obj());
    let tz = zone_db::get_time_zone(&zone_db::local_time_type_at(&rules, secs));
    // `Timestamp.toWallTime tm tz.offset`
    let wall = duration_nanos(tm.as_obj()) + int_of(tz.offset().as_obj()) * NANOS;
    date_time(plain_date_time_of_wall(wall), tm, rules, tz)
}

/// `Std.Time.DateTime.ofPlainDateTime pdt zr`: `pdt` read as local time in the zone in effect at
/// that wall time.
pub(crate) fn of_plain_date_time(pdt: PlainDateTime, zr: ZoneRules) -> DateTime {
    let wall = plain_date_time_to_wall(&pdt);
    let tz = zone_db::get_time_zone(&zone_db::local_time_type_at_wall(&zr, wall));
    // `wt.toTimestamp tz.offset`
    let tm = Timestamp::from_obj(duration_of_nanos(
        wall - int_of(tz.offset().as_obj()) * NANOS,
    ));
    date_time(pdt, tm, zr, tz)
}

/// `ZoneRules.ofTimeZone tz`: one wall-clock local time type, no transitions.
pub(crate) fn zone_rules_of_time_zone(tz: &TimeZone) -> ZoneRules {
    let ltt = LocalTimeType::mk(
        tz.offset().clone(),
        tz.is_dst(),
        tz.abbreviation().clone(),
        StdWall::Wall,
        UTLocal::Local,
        tz.name().clone(),
    );
    {
        use lean_types::OptionApi as _;
        ZoneRules::mk(ltt, lean_obj::LArray::new(), lean_types::Option::none())
    }
}

/// `DateTime.toPlainDateTime dt` (`dt.date.get`).
fn plain_date_time(dt: &DateTime) -> &PlainDateTime {
    LThunk::<PlainDateTime>::cast_ref(dt.date().as_obj()).get()
}

/// `Std.Time.DateTime.toPlainDate dt`.
#[lean_obj::lean_export("Std.Time.DateTime.toPlainDate", boxed)]
pub fn to_plain_date(dt: &DateTime) -> PlainDate {
    plain_date_time(dt).date().clone()
}

/// `Std.Time.DateTime.now`: the current time in the local zone (`Database.defaultGetLocalZoneRules`).
#[lean_obj::lean_export("Std.Time.DateTime.now", io, boxed)]
pub fn now() -> IoResult<DateTime> {
    let tm = timestamp_now()?;
    let rules = zone_db::default_get_local_zone_rules()?;
    Ok(of_timestamp(tm, rules))
}

/// `Std.Time.PlainDate.now`: `PlainDateTime.now`'s date (the current wall time in the local zone).
#[lean_obj::lean_export("Std.Time.PlainDate.now", io, boxed)]
pub fn plain_date_now() -> IoResult<PlainDate> {
    let tm = timestamp_now()?;
    let rules = zone_db::default_get_local_zone_rules()?;
    let ltt = zone_db::local_time_type_at(&rules, duration_seconds(tm.as_obj()));
    let wall = duration_nanos(tm.as_obj()) + int_of(ltt.gmt_offset().as_obj()) * NANOS;
    Ok(plain_date_time_of_wall(wall).date().clone())
}

#[cfg(test)]
mod tests {
    use super::super::format::{
        to_iso8601_string, to_lean_date_time_string, to_lean_date_time_with_identifier_string,
        to_lean_time24_hour,
    };
    use super::*;
    use lean_obj::LString;

    /// `Formats.iso8601` (`uuuu-MM-dd'T'HH:mm:ssXXX`) as compiled Lean builds it, its configuration
    /// without leap seconds (the unit tests run no module initializer, so not `DateFormat.enUS`:
    /// numeric modifiers read no symbol).
    fn iso8601() -> Obj {
        let modifier = |tag: u8, presentation: Obj| {
            let part = Obj::new_ctor(tag, [presentation], 0).finish();
            Obj::new_ctor(1, [part], 0).finish()
        };
        let literal = |s: &str| Obj::new_ctor(0, [LString::new(s).into_obj()], 0).finish();
        let two = || Obj::boxed(2);
        // `Number ⊕ Text`'s `inl` of a padding of 2
        let month = Obj::new_ctor(0, [two()], 0).finish();
        // `X` with `OffsetX.hourMinuteColon` (a scalar presentation)
        let offset_part = Obj::new_ctor(33, [], 1).u8(0, 2).finish();
        let parts = vec![
            modifier(1, Obj::boxed(2)),
            literal("-"),
            modifier(4, month),
            literal("-"),
            modifier(6, two()),
            literal("T"),
            modifier(22, two()),
            literal(":"),
            modifier(23, two()),
            literal(":"),
            modifier(24, two()),
            Obj::new_ctor(1, [offset_part], 0).finish(),
        ];
        let string = parts
            .into_iter()
            .rev()
            .fold(Obj::boxed(0), |t, h| Obj::new_ctor(1, [h, t], 0).finish());
        // `DateFormat`: `minimalDaysInFirstWeek`, `symbols`, then `firstDayOfWeek` (Sunday)
        let dateformat = Obj::new_ctor(0, [Obj::boxed(1), Obj::boxed(0)], 1)
            .u8(0, 6)
            .finish();
        let config = Obj::new_ctor(0, [dateformat], 1).u8(0, 0).finish();
        Obj::new_ctor(0, [config, string], 0).finish()
    }

    fn show(pdt: PlainDateTime) -> String {
        to_lean_date_time_string(pdt).as_str().to_string()
    }

    /// spec 002 FR29: `PlainDateTime.ofWallTime` as Lean computes it (each value printed by stock
    /// Lean v4.36.0): before the epoch, past it, at year 1, a nanosecond before it; and back through
    /// `PlainDateTime.toWallTime`.
    #[test]
    fn wall_times_become_civil_date_times() {
        for (nanos, text) in [
            (-1_500_000_000, "1969-12-31T23:59:58.500000000"),
            (1_734_318_000_123_456_789, "2024-12-16T03:00:00.123456789"),
            (-62_135_596_800_000_000_000, "0001-01-01T00:00:00.000000000"),
            (-1, "1969-12-31T23:59:59.999999999"),
            (951_782_400_000_000_000, "2000-02-29T00:00:00.000000000"),
        ] {
            assert_eq!(show(plain_date_time_of_wall(nanos)), text);
            assert_eq!(
                plain_date_time_to_wall(&plain_date_time_of_wall(nanos)),
                nanos
            );
        }
        assert_eq!(
            to_lean_time24_hour(plain_time_of_nanos(3_723_000_000_042)).as_str(),
            "01:02:03.000000042"
        );
    }

    fn utc() -> ZoneRules {
        use lean_types::OptionApi as _;
        super::super::zoned::fixed_offset_zone(
            lean_types::lean_std::time::internal::unit_val::UnitVal::from_obj(int_obj(0)),
            lean_types::Option::some(LString::new("UTC")),
            lean_types::Option::some(LString::new("UTC")),
        )
    }

    /// spec 002 FR29: `DateTime.ofTimestamp` and `toPlainDate`, `toISO8601String`,
    /// `fromISO8601String` (`GenericFormat.parse` through the date builder) and
    /// `toLeanDateTimeWithIdentifierString`, each as stock Lean prints it.
    #[test]
    fn date_times_format_and_parse_as_lean_does() {
        let tm = Timestamp::from_obj(duration_of_nanos(1_734_318_000 * NANOS));
        let dt = of_timestamp(tm, utc());
        assert_eq!(
            to_iso8601_string(dt.clone()).as_str(),
            "2024-12-16T03:00:00Z"
        );
        let date = to_plain_date(&dt);
        assert_eq!(
            (
                date.year().to_i64(),
                int_of(date.month()),
                int_of(date.day())
            ),
            (Some(2024), 12, 16)
        );
        let format = iso8601();
        let parsed = |s: &str| super::super::parse::generic_parse(&format, None, s);
        let pst = parsed("2024-12-16T03:40:00-08:00").unwrap();
        assert_eq!(
            to_lean_date_time_with_identifier_string(pst.clone()).as_str(),
            "2024-12-16T03:40:00.000000000[-08:00]"
        );
        assert_eq!(
            to_iso8601_string(pst.clone()).as_str(),
            "2024-12-16T03:40:00-08:00"
        );
        // the timestamp is the wall time less the offset
        assert_eq!(
            duration_nanos(pst.timestamp().as_obj()),
            1_734_349_200 * NANOS
        );
        assert_eq!(
            parsed("2024-02-30T03:40:00Z").unwrap_err(),
            "offset 20: could not parse the date"
        );
        assert_eq!(
            parsed("2024-02-29T23:59:60+05:30").unwrap_err(),
            "offset 19: need a natural number in the interval of 0 to 59"
        );
        assert_eq!(
            parsed("2024-02-29T23:59:00+05:30 ").unwrap_err(),
            "offset 25: expected end of input"
        );
    }
}
