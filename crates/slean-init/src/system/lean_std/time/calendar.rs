//! Std.Time's calendar arithmetic (src/Std/Time/DateTime/Timestamp.lean, DateTime/WallTime.lean,
//! Date/PlainDate.lean, and the `Ord` instances of Date/Unit/*.lean and Time/Unit/*.lean): a
//! timestamp and a wall time are each their `Duration` (a structure of one field), and adding an
//! offset adds its nanoseconds (`Duration.add`: `ofNanoseconds` of the sum of both sides'
//! `toNanoseconds`); a date moves through its epoch day.

use lean_obj::{Int, Obj, Value as _};
use lean_types::init::data::ord::basic::Ordering;
use lean_types::lean_std::time::date::plain_date::PlainDate;
use lean_types::lean_std::time::date_time::timestamp::Timestamp;
use lean_types::lean_std::time::date_time::wall_time::WallTime;
use lean_types::lean_std::time::duration::Duration;
use lean_types::lean_std::time::internal::unit_val::UnitVal;

/// Nanoseconds in one unit of each offset.
const NANOSECOND: i64 = 1;
const MILLISECOND: i64 = 1_000_000;
const SECOND: i64 = 1_000_000_000;
const MINUTE: i64 = 60 * SECOND;
const HOUR: i64 = 3_600 * SECOND;
const DAY: i64 = 86_400 * SECOND;
const WEEK: i64 = 604_800 * SECOND;

/// `Duration.toNanoseconds d`: `second * 1000000000 + nano`.
fn nanos(d: &Obj) -> Int {
    let c = d.ctor().expect("a Duration");
    Int::cast_ref(c.field(0))
        .mul(&Int::from_i64(SECOND))
        .add(Int::cast_ref(c.field(1)))
}

/// The duration `d` plus `delta` nanoseconds.
fn plus(d: &Obj, delta: Int) -> Obj {
    super::duration::of_nanoseconds_int(nanos(d).add(&delta)).into_obj()
}

/// `n` units of `unit` nanoseconds, negated for a subtraction.
fn units(n: &UnitVal, unit: i64, sub: bool) -> Int {
    let v = Int::cast_ref(n.as_obj()).mul(&Int::from_i64(unit));
    if sub { v.neg() } else { v }
}

/// A duration's nanoseconds, negated for a subtraction (`Duration.sub` adds `d.neg`).
fn duration(d: &Duration, sub: bool) -> Int {
    let v = nanos(d.as_obj());
    if sub { v.neg() } else { v }
}

macro_rules! shifts {
    ($ty:ident: $($(#[$doc:meta])* $name:ident = $unit:expr, $sub:expr;)*) => {
        $(
            $(#[$doc])*
            pub fn $name(t: &$ty, n: &UnitVal) -> $ty {
                $ty::from_obj(plus(t.as_obj(), units(n, $unit, $sub)))
            }
        )*
    };
}

shifts! { Timestamp:
    /// `Std.Time.Timestamp.addNanoseconds t s`: `⟨t.val + s⟩`.
    timestamp_add_nanoseconds = NANOSECOND, false;
    /// `Std.Time.Timestamp.subNanoseconds t s`: `⟨t.val - s⟩`.
    timestamp_sub_nanoseconds = NANOSECOND, true;
    /// `Std.Time.Timestamp.addMilliseconds t s`.
    timestamp_add_milliseconds = MILLISECOND, false;
    /// `Std.Time.Timestamp.subMilliseconds t s`.
    timestamp_sub_milliseconds = MILLISECOND, true;
    /// `Std.Time.Timestamp.addSeconds t s`.
    timestamp_add_seconds = SECOND, false;
    /// `Std.Time.Timestamp.subSeconds t s`.
    timestamp_sub_seconds = SECOND, true;
    /// `Std.Time.Timestamp.addMinutes t m`.
    timestamp_add_minutes = MINUTE, false;
    /// `Std.Time.Timestamp.subMinutes t m`.
    timestamp_sub_minutes = MINUTE, true;
    /// `Std.Time.Timestamp.addHours t h`.
    timestamp_add_hours = HOUR, false;
    /// `Std.Time.Timestamp.subHours t h`.
    timestamp_sub_hours = HOUR, true;
    /// `Std.Time.Timestamp.addDays t d`.
    timestamp_add_days = DAY, false;
    /// `Std.Time.Timestamp.subDays t d`.
    timestamp_sub_days = DAY, true;
    /// `Std.Time.Timestamp.addWeeks t w`.
    timestamp_add_weeks = WEEK, false;
    /// `Std.Time.Timestamp.subWeeks t w`.
    timestamp_sub_weeks = WEEK, true;
}

shifts! { WallTime:
    /// `Std.Time.WallTime.addNanoseconds t s`: `⟨t.val + s⟩`.
    wall_time_add_nanoseconds = NANOSECOND, false;
    /// `Std.Time.WallTime.subNanoseconds t s`.
    wall_time_sub_nanoseconds = NANOSECOND, true;
    /// `Std.Time.WallTime.addMilliseconds t s`.
    wall_time_add_milliseconds = MILLISECOND, false;
    /// `Std.Time.WallTime.subMilliseconds t s`.
    wall_time_sub_milliseconds = MILLISECOND, true;
    /// `Std.Time.WallTime.addSeconds t s`.
    wall_time_add_seconds = SECOND, false;
    /// `Std.Time.WallTime.subSeconds t s`.
    wall_time_sub_seconds = SECOND, true;
    /// `Std.Time.WallTime.addMinutes t m`.
    wall_time_add_minutes = MINUTE, false;
    /// `Std.Time.WallTime.subMinutes t m`.
    wall_time_sub_minutes = MINUTE, true;
    /// `Std.Time.WallTime.addHours t h`.
    wall_time_add_hours = HOUR, false;
    /// `Std.Time.WallTime.subHours t h`.
    wall_time_sub_hours = HOUR, true;
    /// `Std.Time.WallTime.addDays t d`.
    wall_time_add_days = DAY, false;
    /// `Std.Time.WallTime.subDays t d`.
    wall_time_sub_days = DAY, true;
    /// `Std.Time.WallTime.addWeeks t w`.
    wall_time_add_weeks = WEEK, false;
    /// `Std.Time.WallTime.subWeeks t w`.
    wall_time_sub_weeks = WEEK, true;
}

/// `Std.Time.Timestamp.addDuration t d`: `⟨t.val + d⟩`.
pub fn timestamp_add_duration(t: &Timestamp, d: &Duration) -> Timestamp {
    Timestamp::from_obj(plus(t.as_obj(), duration(d, false)))
}

/// `Std.Time.Timestamp.subDuration t d`: `⟨t.val - d⟩`.
pub fn timestamp_sub_duration(t: &Timestamp, d: &Duration) -> Timestamp {
    Timestamp::from_obj(plus(t.as_obj(), duration(d, true)))
}

/// `Std.Time.WallTime.addDuration t d`.
pub fn wall_time_add_duration(t: &WallTime, d: &Duration) -> WallTime {
    WallTime::from_obj(plus(t.as_obj(), duration(d, false)))
}

/// `Std.Time.WallTime.subDuration t d`.
pub fn wall_time_sub_duration(t: &WallTime, d: &Duration) -> WallTime {
    WallTime::from_obj(plus(t.as_obj(), duration(d, true)))
}

/// `PlainDate.ofEpochDay days` (Date/PlainDate.lean: Howard Hinnant's `civil_from_days`, its
/// divisions `tdiv`): the year, month and day `days` after 1970-01-01.
pub(crate) fn civil_from_days(days: i64) -> (i64, i64, i64) {
    let z = days + 719_468;
    let era = (if z >= 0 { z } else { z - 146_096 }) / 146_097;
    let doe = z - era * 146_097;
    let yoe = (doe - doe / 1_460 + doe / 36_524 - doe / 146_096) / 365;
    let y = yoe + era * 400;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = doy - (153 * mp + 2) / 5 + 1;
    let m = mp + if mp < 10 { 3 } else { -9 };
    (if m <= 2 { y + 1 } else { y }, m, d)
}

/// `date` moved by `days` days: `ofEpochDay (date.toEpochDay + days)`.
fn date_plus(date: PlainDate, days: i64) -> PlainDate {
    let c = date.as_obj().ctor().expect("a PlainDate");
    let i = |k: usize| Int::cast_ref(c.field(k)).to_i64().unwrap_or(0);
    let (y, m, d) = civil_from_days(super::format::to_epoch_day(i(0), i(1), i(2)) + days);
    let int = |v: i64| Int::from_i64(v).into_obj();
    PlainDate::from_obj(Obj::new_ctor(0, [int(y), int(m), int(d)], 0).finish())
}

/// An offset's value (days or weeks).
fn val(n: &UnitVal) -> i64 {
    Int::cast_ref(n.as_obj()).to_i64().unwrap_or(0)
}

/// `Std.Time.PlainDate.addDays date days`.
pub fn plain_date_add_days(date: PlainDate, days: &UnitVal) -> PlainDate {
    date_plus(date, val(days))
}

/// `Std.Time.PlainDate.subDays date days`: `addDays date (-days)`.
pub fn plain_date_sub_days(date: PlainDate, days: &UnitVal) -> PlainDate {
    date_plus(date, -val(days))
}

/// `Std.Time.PlainDate.addWeeks date weeks`: `weeks.toDays` days.
pub fn plain_date_add_weeks(date: PlainDate, weeks: &UnitVal) -> PlainDate {
    date_plus(date, 7 * val(weeks))
}

/// `Std.Time.PlainDate.subWeeks date weeks`: `addWeeks date (-weeks)`.
pub fn plain_date_sub_weeks(date: PlainDate, weeks: &UnitVal) -> PlainDate {
    date_plus(date, -7 * val(weeks))
}

/// `compareOn (·.val)` of two `Int`-valued units (an ordinal's `Bounded` `Ord`, an offset's
/// `UnitVal` `Ord`).
fn compare(a: &Int, b: &Int) -> Ordering {
    match a.cmp(b) {
        core::cmp::Ordering::Less => Ordering::Lt,
        core::cmp::Ordering::Equal => Ordering::Eq,
        core::cmp::Ordering::Greater => Ordering::Gt,
    }
}

macro_rules! compares {
    ($($(#[$doc:meta])* $name:ident;)*) => {
        $(
            $(#[$doc])*
            pub fn $name(a: &Obj, b: &Obj) -> Ordering {
                compare(Int::cast_ref(a), Int::cast_ref(b))
            }
        )*
    };
}

compares! {
    /// `Std.Time.Day.instOrdOrdinal`'s `compare`.
    day_ordinal_compare;
    /// `Std.Time.Hour.instOrdOrdinal`'s `compare`.
    hour_ordinal_compare;
    /// `Std.Time.Minute.instOrdOrdinal`'s `compare`.
    minute_ordinal_compare;
    /// `Std.Time.Month.instOrdOrdinal`'s `compare`.
    month_ordinal_compare;
    /// `Std.Time.Nanosecond.instOrdOrdinal`'s `compare`.
    nanosecond_ordinal_compare;
    /// `Std.Time.Nanosecond.instOrdSpan`'s `compare`.
    nanosecond_span_compare;
}

/// `Std.Time.Second.instOrdOffset`'s `compare`.
pub fn second_offset_compare(a: &UnitVal, b: &UnitVal) -> Ordering {
    compare(Int::cast_ref(a.as_obj()), Int::cast_ref(b.as_obj()))
}

/// `Std.Time.Year.instOrdOffset`'s `compare` (a year offset is an `Int`).
pub fn year_offset_compare(a: &Int, b: &Int) -> Ordering {
    compare(a, b)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn int(o: &Obj) -> i64 {
        Int::cast_ref(o).to_i64().unwrap()
    }

    fn duration_of(secs: i64, nanos: i64) -> Obj {
        Obj::new_ctor(
            0,
            [
                Int::from_i64(secs).into_obj(),
                Int::from_i64(nanos).into_obj(),
            ],
            0,
        )
        .finish()
    }

    /// spec 002 FR29: a timestamp moves by its offsets' nanoseconds, normalized as
    /// `Duration.ofNanoseconds` does (the nanoseconds of the seconds' sign).
    #[test]
    fn timestamps_and_wall_times_move_by_their_offsets() {
        let t = Timestamp::from_obj(duration_of(10, 500_000_000));
        let unit = |n: i64| UnitVal::from_obj(Int::from_i64(n).into_obj());
        let fields = |o: &Obj| {
            let c = o.ctor().unwrap();
            (int(c.field(0)), int(c.field(1)))
        };
        assert_eq!(
            fields(timestamp_add_days(&t, &unit(1)).as_obj()),
            (86_410, 500_000_000)
        );
        assert_eq!(
            fields(timestamp_sub_seconds(&t, &unit(11)).as_obj()),
            (0, -500_000_000)
        );
        assert_eq!(
            fields(timestamp_add_milliseconds(&t, &unit(600)).as_obj()),
            (11, 100_000_000)
        );
        let w = WallTime::from_obj(duration_of(-1, -5));
        // -1 s - 5 ns + 10 ns = -999999995 ns: 0 s and -999999995 ns
        assert_eq!(
            fields(wall_time_add_nanoseconds(&w, &unit(10)).as_obj()),
            (0, -999_999_995)
        );
        let d = Duration::from_obj(duration_of(2, 0));
        assert_eq!(
            fields(timestamp_sub_duration(&t, &d).as_obj()),
            (8, 500_000_000)
        );
    }

    /// spec 002 FR29: a date moves through its epoch day (`PlainDate.ofEpochDay`), across months,
    /// leap days and years.
    #[test]
    fn dates_move_by_days_and_weeks() {
        assert_eq!(civil_from_days(0), (1970, 1, 1));
        assert_eq!(civil_from_days(-1), (1969, 12, 31));
        assert_eq!(civil_from_days(11_016), (2000, 2, 29));
        for days in [-800_000i64, -1, 0, 59, 365, 11_016, 20_000, 800_000] {
            let (y, m, d) = civil_from_days(days);
            assert_eq!(super::super::format::to_epoch_day(y, m, d), days);
        }
        let date = |y: i64, m: i64, d: i64| {
            let int = |v: i64| Int::from_i64(v).into_obj();
            PlainDate::from_obj(Obj::new_ctor(0, [int(y), int(m), int(d)], 0).finish())
        };
        let unit = |n: i64| UnitVal::from_obj(Int::from_i64(n).into_obj());
        let ymd = |p: PlainDate| {
            let c = p.as_obj().ctor().unwrap();
            (int(c.field(0)), int(c.field(1)), int(c.field(2)))
        };
        assert_eq!(
            ymd(plain_date_add_days(date(2024, 2, 28), &unit(1))),
            (2024, 2, 29)
        );
        assert_eq!(
            ymd(plain_date_add_weeks(date(2024, 12, 30), &unit(1))),
            (2025, 1, 6)
        );
        assert_eq!(
            ymd(plain_date_sub_days(date(2025, 3, 1), &unit(1))),
            (2025, 2, 28)
        );
        assert_eq!(
            ymd(plain_date_sub_weeks(date(2025, 1, 6), &unit(1))),
            (2024, 12, 30)
        );
    }

    /// spec 002 FR29: the units' `Ord` compares their values.
    #[test]
    fn units_compare_by_value() {
        let i = |v: i64| Int::from_i64(v).into_obj();
        assert_eq!(day_ordinal_compare(&i(3), &i(5)), Ordering::Lt);
        assert_eq!(nanosecond_span_compare(&i(-1), &i(-1)), Ordering::Eq);
        assert_eq!(
            year_offset_compare(Int::cast_ref(&i(2025)), Int::cast_ref(&i(-1))),
            Ordering::Gt
        );
    }
}
