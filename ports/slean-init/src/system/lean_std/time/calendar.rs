//! Std.Time's calendar arithmetic (src/Std/Time/DateTime/Timestamp.lean, DateTime/WallTime.lean,
//! Date/PlainDate.lean, and the `Ord` instances of Date/Unit/*.lean and Time/Unit/*.lean): a
//! timestamp and a wall time are each their `Duration` (a structure of one field), and adding an
//! offset adds its nanoseconds (`Duration.add`: `ofNanoseconds` of the sum of both sides'
//! `toNanoseconds`); a date moves through its epoch day.

use super::date_time::{
    epoch_day, plain_date_time_of_wall, plain_date_time_to_wall, plain_time_of_nanos,
    plain_time_to_nanos,
};
use super::duration::{of_nanos, to_nanos};
use super::exact::Exact;
use lean_obj::{Int, Obj, Value as _};
use lean_types::init::data::ord::basic::Ordering;
use lean_types::lean_std::time::date::plain_date::{PlainDate, PlainDateApi as _};
use lean_types::lean_std::time::date_time::plain_date_time::{
    PlainDateTime, PlainDateTimeApi as _,
};
use lean_types::lean_std::time::date_time::timestamp::Timestamp;
use lean_types::lean_std::time::date_time::wall_time::WallTime;
use lean_types::lean_std::time::date_time::{DateTime, DateTimeApi as _};
use lean_types::lean_std::time::duration::Duration;
use lean_types::lean_std::time::internal::unit_val::UnitVal;
use lean_types::lean_std::time::time::plain_time::PlainTime;

/// Nanoseconds in one unit of each offset.
const NANOSECOND: i64 = 1;
const MILLISECOND: i64 = 1_000_000;
const SECOND: i64 = 1_000_000_000;
const MINUTE: i64 = 60 * SECOND;
const HOUR: i64 = 3_600 * SECOND;
const DAY: i64 = 86_400 * SECOND;
const WEEK: i64 = 604_800 * SECOND;

/// The duration `d` plus `delta` nanoseconds.
fn plus(d: &Obj, delta: &Exact) -> Obj {
    of_nanos(&(to_nanos(d) + delta)).into_obj()
}

/// The offset `n`, whose unit is `unit` nanoseconds (or days), in those; negated for a subtraction.
fn units(n: &UnitVal, unit: i64, sub: bool) -> Exact {
    Exact::of(n.as_obj()) * if sub { -unit } else { unit }
}

/// A duration's nanoseconds, negated for a subtraction (`Duration.sub` adds `d.neg`).
fn duration(d: &Duration, sub: bool) -> Exact {
    let v = to_nanos(d.as_obj());
    if sub { -&v } else { v }
}

macro_rules! shifts {
    ($ty:ident: $($(#[$doc:meta])* $name:ident = $unit:expr, $sub:expr;)*) => {
        $(
            $(#[$doc])*
            pub fn $name(t: &$ty, n: &UnitVal) -> $ty {
                $ty::from_obj(plus(t.as_obj(), &units(n, $unit, $sub)))
            }
        )*
    };
}

shifts! { Timestamp:
    /// `Std.Time.Timestamp.addNanoseconds t s`: `⟨t.val + s⟩`.
    #[lean_obj::lean_export("Std.Time.Timestamp.addNanoseconds", boxed)] timestamp_add_nanoseconds = NANOSECOND, false;
    /// `Std.Time.Timestamp.subNanoseconds t s`: `⟨t.val - s⟩`.
    #[lean_obj::lean_export("Std.Time.Timestamp.subNanoseconds", boxed)] timestamp_sub_nanoseconds = NANOSECOND, true;
    /// `Std.Time.Timestamp.addMilliseconds t s`.
    #[lean_obj::lean_export("Std.Time.Timestamp.addMilliseconds", boxed)] timestamp_add_milliseconds = MILLISECOND, false;
    /// `Std.Time.Timestamp.subMilliseconds t s`.
    #[lean_obj::lean_export("Std.Time.Timestamp.subMilliseconds", boxed)] timestamp_sub_milliseconds = MILLISECOND, true;
    /// `Std.Time.Timestamp.addSeconds t s`.
    #[lean_obj::lean_export("Std.Time.Timestamp.addSeconds", boxed)] timestamp_add_seconds = SECOND, false;
    /// `Std.Time.Timestamp.subSeconds t s`.
    #[lean_obj::lean_export("Std.Time.Timestamp.subSeconds", boxed)] timestamp_sub_seconds = SECOND, true;
    /// `Std.Time.Timestamp.addMinutes t m`.
    #[lean_obj::lean_export("Std.Time.Timestamp.addMinutes", boxed)] timestamp_add_minutes = MINUTE, false;
    /// `Std.Time.Timestamp.subMinutes t m`.
    #[lean_obj::lean_export("Std.Time.Timestamp.subMinutes", boxed)] timestamp_sub_minutes = MINUTE, true;
    /// `Std.Time.Timestamp.addHours t h`.
    #[lean_obj::lean_export("Std.Time.Timestamp.addHours", boxed)] timestamp_add_hours = HOUR, false;
    /// `Std.Time.Timestamp.subHours t h`.
    #[lean_obj::lean_export("Std.Time.Timestamp.subHours", boxed)] timestamp_sub_hours = HOUR, true;
    /// `Std.Time.Timestamp.addDays t d`.
    #[lean_obj::lean_export("Std.Time.Timestamp.addDays", boxed)] timestamp_add_days = DAY, false;
    /// `Std.Time.Timestamp.subDays t d`.
    #[lean_obj::lean_export("Std.Time.Timestamp.subDays", boxed)] timestamp_sub_days = DAY, true;
    /// `Std.Time.Timestamp.addWeeks t w`.
    #[lean_obj::lean_export("Std.Time.Timestamp.addWeeks", boxed)] timestamp_add_weeks = WEEK, false;
    /// `Std.Time.Timestamp.subWeeks t w`.
    #[lean_obj::lean_export("Std.Time.Timestamp.subWeeks", boxed)] timestamp_sub_weeks = WEEK, true;
}

shifts! { WallTime:
    /// `Std.Time.WallTime.addNanoseconds t s`: `⟨t.val + s⟩`.
    #[lean_obj::lean_export("Std.Time.WallTime.addNanoseconds", boxed)] wall_time_add_nanoseconds = NANOSECOND, false;
    /// `Std.Time.WallTime.subNanoseconds t s`.
    #[lean_obj::lean_export("Std.Time.WallTime.subNanoseconds", boxed)] wall_time_sub_nanoseconds = NANOSECOND, true;
    /// `Std.Time.WallTime.addMilliseconds t s`.
    #[lean_obj::lean_export("Std.Time.WallTime.addMilliseconds", boxed)] wall_time_add_milliseconds = MILLISECOND, false;
    /// `Std.Time.WallTime.subMilliseconds t s`.
    #[lean_obj::lean_export("Std.Time.WallTime.subMilliseconds", boxed)] wall_time_sub_milliseconds = MILLISECOND, true;
    /// `Std.Time.WallTime.addSeconds t s`.
    #[lean_obj::lean_export("Std.Time.WallTime.addSeconds", boxed)] wall_time_add_seconds = SECOND, false;
    /// `Std.Time.WallTime.subSeconds t s`.
    #[lean_obj::lean_export("Std.Time.WallTime.subSeconds", boxed)] wall_time_sub_seconds = SECOND, true;
    /// `Std.Time.WallTime.addMinutes t m`.
    #[lean_obj::lean_export("Std.Time.WallTime.addMinutes", boxed)] wall_time_add_minutes = MINUTE, false;
    /// `Std.Time.WallTime.subMinutes t m`.
    #[lean_obj::lean_export("Std.Time.WallTime.subMinutes", boxed)] wall_time_sub_minutes = MINUTE, true;
    /// `Std.Time.WallTime.addHours t h`.
    #[lean_obj::lean_export("Std.Time.WallTime.addHours", boxed)] wall_time_add_hours = HOUR, false;
    /// `Std.Time.WallTime.subHours t h`.
    #[lean_obj::lean_export("Std.Time.WallTime.subHours", boxed)] wall_time_sub_hours = HOUR, true;
    /// `Std.Time.WallTime.addDays t d`.
    #[lean_obj::lean_export("Std.Time.WallTime.addDays", boxed)] wall_time_add_days = DAY, false;
    /// `Std.Time.WallTime.subDays t d`.
    #[lean_obj::lean_export("Std.Time.WallTime.subDays", boxed)] wall_time_sub_days = DAY, true;
    /// `Std.Time.WallTime.addWeeks t w`.
    #[lean_obj::lean_export("Std.Time.WallTime.addWeeks", boxed)] wall_time_add_weeks = WEEK, false;
    /// `Std.Time.WallTime.subWeeks t w`.
    #[lean_obj::lean_export("Std.Time.WallTime.subWeeks", boxed)] wall_time_sub_weeks = WEEK, true;
}

/// `Std.Time.Timestamp.addDuration t d`: `⟨t.val + d⟩`.
#[lean_obj::lean_export("Std.Time.Timestamp.addDuration", boxed)]
pub fn timestamp_add_duration(t: &Timestamp, d: &Duration) -> Timestamp {
    Timestamp::from_obj(plus(t.as_obj(), &duration(d, false)))
}

/// `Std.Time.Timestamp.subDuration t d`: `⟨t.val - d⟩`.
#[lean_obj::lean_export("Std.Time.Timestamp.subDuration", boxed)]
pub fn timestamp_sub_duration(t: &Timestamp, d: &Duration) -> Timestamp {
    Timestamp::from_obj(plus(t.as_obj(), &duration(d, true)))
}

/// `Std.Time.WallTime.addDuration t d`.
#[lean_obj::lean_export("Std.Time.WallTime.addDuration", boxed)]
pub fn wall_time_add_duration(t: &WallTime, d: &Duration) -> WallTime {
    WallTime::from_obj(plus(t.as_obj(), &duration(d, false)))
}

/// `Std.Time.WallTime.subDuration t d`.
#[lean_obj::lean_export("Std.Time.WallTime.subDuration", boxed)]
pub fn wall_time_sub_duration(t: &WallTime, d: &Duration) -> WallTime {
    WallTime::from_obj(plus(t.as_obj(), &duration(d, true)))
}

<<<<<<< branch
/// `PlainDate.ofEpochDay days` (Date/PlainDate.lean: Howard Hinnant's `civil_from_days`, its
/// divisions `tdiv`): the year, month and day `days` after 1970-01-01.
pub(crate) fn civil_from_days(days: i128) -> (i128, i128, i128) {
||||||| base
/// `PlainDate.ofEpochDay days` (Date/PlainDate.lean: Howard Hinnant's `civil_from_days`, its
/// divisions `tdiv`): the year, month and day `days` after 1970-01-01.
pub(crate) fn civil_from_days(days: i64) -> (i64, i64, i64) {
=======
/// `PlainDate.ofEpochDay days` (Date/PlainDate.lean: Howard Hinnant's `civil_from_days`): the year,
/// month and day `days` after 1970-01-01. Lean's `(if z ≥ 0 then z else z - 146096).tdiv 146097` is
/// `z`'s `ediv`, and what the era leaves of `z` its `emod`.
pub(crate) fn civil_from_days(days: &Exact) -> (Exact, i64, i64) {
>>>>>>> main
    let z = days + 719_468;
    let era = z.ediv(146_097);
    let doe = z.emod(146_097);
    let yoe = (doe - doe / 1_460 + doe / 36_524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = doy - (153 * mp + 2) / 5 + 1;
    let m = mp + if mp < 10 { 3 } else { -9 };
    (era * 400 + yoe + i64::from(m <= 2), m, d)
}

/// `date` moved by `days` days: `ofEpochDay (date.toEpochDay + days)`.
<<<<<<< branch
fn date_plus(date: PlainDate, days: i64) -> PlainDate {
    let c = date.as_obj().ctor().expect("a PlainDate");
    let i = |k: usize| Int::cast_ref(c.field(k)).to_i64().unwrap_or(0);
    let (y, m, d) = civil_from_days((super::format::to_epoch_day(i(0), i(1), i(2)) + days).into());
    let int = super::date_time::int_obj;
    PlainDate::from_obj(Obj::new_ctor(0, [int(y), int(m), int(d)], 0).finish())
}

/// An offset's value (days or weeks).
fn val(n: &UnitVal) -> i64 {
    Int::cast_ref(n.as_obj()).to_i64().unwrap_or(0)
||||||| base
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
=======
fn date_plus(date: &PlainDate, days: &Exact) -> PlainDate {
    let (y, m, d) = civil_from_days(&(epoch_day(date) + days));
    PlainDate::mk(
        y.to_int(),
        Int::from_i64(m).into_obj(),
        Int::from_i64(d).into_obj(),
    )
>>>>>>> main
}

/// `Std.Time.PlainDate.addDays date days`.
#[lean_obj::lean_export("Std.Time.PlainDate.addDays", boxed)]
pub fn plain_date_add_days(date: PlainDate, n: &UnitVal) -> PlainDate {
    date_plus(&date, &units(n, 1, false))
}

/// `Std.Time.PlainDate.subDays date days`: `addDays date (-days)`.
#[lean_obj::lean_export("Std.Time.PlainDate.subDays", boxed)]
pub fn plain_date_sub_days(date: PlainDate, n: &UnitVal) -> PlainDate {
    date_plus(&date, &units(n, 1, true))
}

/// `Std.Time.PlainDate.addWeeks date weeks`: `weeks.toDays` days.
#[lean_obj::lean_export("Std.Time.PlainDate.addWeeks", boxed)]
pub fn plain_date_add_weeks(date: PlainDate, weeks: &UnitVal) -> PlainDate {
    date_plus(&date, &units(weeks, 7, false))
}

/// `Std.Time.PlainDate.subWeeks date weeks`: `addWeeks date (-weeks)`.
#[lean_obj::lean_export("Std.Time.PlainDate.subWeeks", boxed)]
pub fn plain_date_sub_weeks(date: PlainDate, weeks: &UnitVal) -> PlainDate {
    date_plus(&date, &units(weeks, 7, true))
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
    #[lean_obj::lean_export("Std.Time.Day.instOrdOrdinal._aux_1", boxed, ret_repr = u8)] day_ordinal_compare;
    /// `Std.Time.Hour.instOrdOrdinal`'s `compare`.
    #[lean_obj::lean_export("Std.Time.Hour.instOrdOrdinal._aux_1", boxed, ret_repr = u8)] hour_ordinal_compare;
    /// `Std.Time.Minute.instOrdOrdinal`'s `compare`.
    #[lean_obj::lean_export("Std.Time.Minute.instOrdOrdinal._aux_1", boxed, ret_repr = u8)] minute_ordinal_compare;
    /// `Std.Time.Month.instOrdOrdinal`'s `compare`.
    #[lean_obj::lean_export("Std.Time.Month.instOrdOrdinal._aux_1", boxed, ret_repr = u8)] month_ordinal_compare;
    /// `Std.Time.Nanosecond.instOrdOrdinal`'s `compare`.
    #[lean_obj::lean_export("Std.Time.Nanosecond.instOrdOrdinal._aux_1", boxed, ret_repr = u8)] nanosecond_ordinal_compare;
    /// `Std.Time.Nanosecond.instOrdSpan`'s `compare`.
    #[lean_obj::lean_export("Std.Time.Nanosecond.instOrdSpan._aux_1", boxed, ret_repr = u8)] nanosecond_span_compare;
}

/// `Std.Time.Second.instOrdOffset`'s `compare`.
#[lean_obj::lean_export("Std.Time.Second.instOrdOffset._aux_1", boxed, ret_repr = u8)]
pub fn second_offset_compare(a: &UnitVal, b: &UnitVal) -> Ordering {
    compare(Int::cast_ref(a.as_obj()), Int::cast_ref(b.as_obj()))
}

/// `Std.Time.Year.instOrdOffset`'s `compare` (a year offset is an `Int`).
#[lean_obj::lean_export("Std.Time.Year.instOrdOffset._aux_1", boxed, ret_repr = u8)]
pub fn year_offset_compare(a: &Int, b: &Int) -> Ordering {
    compare(a, b)
}

// ----- Duration, PlainTime, PlainDateTime and DateTime arithmetic (src/Std/Time/Duration.lean,
// Time/PlainTime.lean, DateTime/PlainDateTime.lean, DateTime.lean) and the unit conversions they
// use (Date/Unit/Day.lean, Week.lean, Time/Unit/Basic.lean)

shifts! { Duration:
    /// `Std.Time.Duration.addNanoseconds t s`: `t.add (ofNanoseconds s)`.
    #[lean_obj::lean_export("Std.Time.Duration.addNanoseconds", boxed)] duration_add_nanoseconds = NANOSECOND, false;
    /// `Std.Time.Duration.subNanoseconds t s`: `t.sub (ofNanoseconds s)`.
    #[lean_obj::lean_export("Std.Time.Duration.subNanoseconds", boxed)] duration_sub_nanoseconds = NANOSECOND, true;
    /// `Std.Time.Duration.addMilliseconds t s`.
    #[lean_obj::lean_export("Std.Time.Duration.addMilliseconds", boxed)] duration_add_milliseconds = MILLISECOND, false;
    /// `Std.Time.Duration.subMilliseconds t s`.
    #[lean_obj::lean_export("Std.Time.Duration.subMilliseconds", boxed)] duration_sub_milliseconds = MILLISECOND, true;
    /// `Std.Time.Duration.addSeconds t s`: `t.add (ofSeconds s)`.
    #[lean_obj::lean_export("Std.Time.Duration.addSeconds", boxed)] duration_add_seconds = SECOND, false;
    /// `Std.Time.Duration.subSeconds t s`.
    #[lean_obj::lean_export("Std.Time.Duration.subSeconds", boxed)] duration_sub_seconds = SECOND, true;
    /// `Std.Time.Duration.addMinutes t m`: `t.addSeconds m.toSeconds`.
    #[lean_obj::lean_export("Std.Time.Duration.addMinutes", boxed)] duration_add_minutes = MINUTE, false;
    /// `Std.Time.Duration.subMinutes t m`.
    #[lean_obj::lean_export("Std.Time.Duration.subMinutes", boxed)] duration_sub_minutes = MINUTE, true;
    /// `Std.Time.Duration.addHours t h`.
    #[lean_obj::lean_export("Std.Time.Duration.addHours", boxed)] duration_add_hours = HOUR, false;
    /// `Std.Time.Duration.subHours t h`.
    #[lean_obj::lean_export("Std.Time.Duration.subHours", boxed)] duration_sub_hours = HOUR, true;
    /// `Std.Time.Duration.addDays t d`.
    #[lean_obj::lean_export("Std.Time.Duration.addDays", boxed)] duration_add_days = DAY, false;
    /// `Std.Time.Duration.subDays t d`.
    #[lean_obj::lean_export("Std.Time.Duration.subDays", boxed)] duration_sub_days = DAY, true;
    /// `Std.Time.Duration.addWeeks t w`.
    #[lean_obj::lean_export("Std.Time.Duration.addWeeks", boxed)] duration_add_weeks = WEEK, false;
    /// `Std.Time.Duration.subWeeks t w`.
    #[lean_obj::lean_export("Std.Time.Duration.subWeeks", boxed)] duration_sub_weeks = WEEK, true;
}

/// `Std.Time.Duration.add t₁ t₂`: `ofNanoseconds (toNanoseconds t₁ + toNanoseconds t₂)`.
#[lean_obj::lean_export("Std.Time.Duration.add", boxed)]
pub fn duration_add(t1: &Duration, t2: &Duration) -> Duration {
    Duration::from_obj(plus(t1.as_obj(), &duration(t2, false)))
}

/// `Std.Time.Duration.sub t₁ t₂`: `t₁.add t₂.neg`.
#[lean_obj::lean_export("Std.Time.Duration.sub", boxed)]
pub fn duration_sub(t1: &Duration, t2: &Duration) -> Duration {
    Duration::from_obj(plus(t1.as_obj(), &duration(t2, true)))
}

/// `Std.Time.Duration.ofSeconds s`: `s` seconds and no nanosecond.
#[lean_obj::lean_export("Std.Time.Duration.ofSeconds")]
pub fn duration_of_seconds(s: UnitVal) -> Duration {
    Duration::from_obj(Obj::new_ctor(0, [s.into_obj(), Int::from_i64(0).into_obj()], 0).finish())
}

/// `PlainTime.toMilliseconds time` (the nanoseconds truncated to milliseconds).
fn plain_time_millis(t: &PlainTime) -> i64 {
    plain_time_to_nanos(t) / MILLISECOND
}

macro_rules! time_shifts {
    ($($(#[$doc:meta])* $name:ident = $unit:expr, $sub:expr;)*) => {
        $(
            $(#[$doc])*
            pub fn $name(time: &PlainTime, n: &UnitVal) -> PlainTime {
                plain_time_of_nanos(&(units(n, $unit, $sub) + plain_time_to_nanos(time)))
            }
        )*
    };
}

time_shifts! {
    /// `Std.Time.PlainTime.addSeconds time s`: `ofNanoseconds (time.toNanoseconds +
    /// s.toNanoseconds)`, wrapping around the day.
    #[lean_obj::lean_export("Std.Time.PlainTime.addSeconds", boxed)] plain_time_add_seconds = SECOND, false;
    /// `Std.Time.PlainTime.subSeconds time s`: `addSeconds time (-s)`.
    #[lean_obj::lean_export("Std.Time.PlainTime.subSeconds", boxed)] plain_time_sub_seconds = SECOND, true;
    /// `Std.Time.PlainTime.addMinutes time m`.
    #[lean_obj::lean_export("Std.Time.PlainTime.addMinutes", boxed)] plain_time_add_minutes = MINUTE, false;
    /// `Std.Time.PlainTime.subMinutes time m`.
    #[lean_obj::lean_export("Std.Time.PlainTime.subMinutes", boxed)] plain_time_sub_minutes = MINUTE, true;
    /// `Std.Time.PlainTime.addHours time h`.
    #[lean_obj::lean_export("Std.Time.PlainTime.addHours", boxed)] plain_time_add_hours = HOUR, false;
    /// `Std.Time.PlainTime.subHours time h`.
    #[lean_obj::lean_export("Std.Time.PlainTime.subHours", boxed)] plain_time_sub_hours = HOUR, true;
    /// `Std.Time.PlainTime.addNanoseconds time n`.
    #[lean_obj::lean_export("Std.Time.PlainTime.addNanoseconds", boxed)] plain_time_add_nanoseconds = NANOSECOND, false;
    /// `Std.Time.PlainTime.subNanoseconds time n`.
    #[lean_obj::lean_export("Std.Time.PlainTime.subNanoseconds", boxed)] plain_time_sub_nanoseconds = NANOSECOND, true;
}

/// `Std.Time.PlainTime.addMilliseconds time ms`: `ofMilliseconds (time.toMilliseconds + ms)`,
/// which drops the time's nanoseconds below a millisecond.
#[lean_obj::lean_export("Std.Time.PlainTime.addMilliseconds", boxed)]
pub fn plain_time_add_milliseconds(time: &PlainTime, ms: &UnitVal) -> PlainTime {
    let total = Exact::of(ms.as_obj()) + plain_time_millis(time);
    plain_time_of_nanos(&(total * MILLISECOND))
}

/// `Std.Time.PlainTime.subMilliseconds time ms`: `addMilliseconds time (-ms)`.
#[lean_obj::lean_export("Std.Time.PlainTime.subMilliseconds", boxed)]
pub fn plain_time_sub_milliseconds(time: &PlainTime, ms: &UnitVal) -> PlainTime {
    let total = Exact::from(plain_time_millis(time)) - Exact::of(ms.as_obj());
    plain_time_of_nanos(&(total * MILLISECOND))
}

/// A date-time's wall time in nanoseconds, moved by `delta` nanoseconds, back as a date-time
/// (`PlainDateTime.addNanoseconds dt n`: `ofWallTime (dt.toWallTime + n)`).
fn date_time_plus(dt: &PlainDateTime, delta: &Exact) -> PlainDateTime {
    plain_date_time_of_wall(&(plain_date_time_to_wall(dt) + delta))
}

macro_rules! date_time_shifts {
    ($($(#[$doc:meta])* $name:ident = $unit:expr, $sub:expr;)*) => {
        $(
            $(#[$doc])*
            pub fn $name(dt: PlainDateTime, n: &UnitVal) -> PlainDateTime {
                date_time_plus(&dt, &units(n, $unit, $sub))
            }
        )*
    };
}

date_time_shifts! {
    /// `Std.Time.PlainDateTime.addNanoseconds dt n`: `ofWallTime (dt.toWallTime + n)`.
    #[lean_obj::lean_export("Std.Time.PlainDateTime.addNanoseconds", boxed)] plain_date_time_add_nanoseconds = NANOSECOND, false;
    /// `Std.Time.PlainDateTime.subNanoseconds dt n`.
    #[lean_obj::lean_export("Std.Time.PlainDateTime.subNanoseconds", boxed)] plain_date_time_sub_nanoseconds = NANOSECOND, true;
    /// `Std.Time.PlainDateTime.addMilliseconds dt ms`.
    #[lean_obj::lean_export("Std.Time.PlainDateTime.addMilliseconds", boxed)] plain_date_time_add_milliseconds = MILLISECOND, false;
    /// `Std.Time.PlainDateTime.subMilliseconds dt ms`.
    #[lean_obj::lean_export("Std.Time.PlainDateTime.subMilliseconds", boxed)] plain_date_time_sub_milliseconds = MILLISECOND, true;
    /// `Std.Time.PlainDateTime.addSeconds dt s`.
    #[lean_obj::lean_export("Std.Time.PlainDateTime.addSeconds", boxed)] plain_date_time_add_seconds = SECOND, false;
    /// `Std.Time.PlainDateTime.subSeconds dt s`.
    #[lean_obj::lean_export("Std.Time.PlainDateTime.subSeconds", boxed)] plain_date_time_sub_seconds = SECOND, true;
    /// `Std.Time.PlainDateTime.addMinutes dt m`.
    #[lean_obj::lean_export("Std.Time.PlainDateTime.addMinutes", boxed)] plain_date_time_add_minutes = MINUTE, false;
    /// `Std.Time.PlainDateTime.subMinutes dt m`.
    #[lean_obj::lean_export("Std.Time.PlainDateTime.subMinutes", boxed)] plain_date_time_sub_minutes = MINUTE, true;
    /// `Std.Time.PlainDateTime.addHours dt h`.
    #[lean_obj::lean_export("Std.Time.PlainDateTime.addHours", boxed)] plain_date_time_add_hours = HOUR, false;
    /// `Std.Time.PlainDateTime.subHours dt h`.
    #[lean_obj::lean_export("Std.Time.PlainDateTime.subHours", boxed)] plain_date_time_sub_hours = HOUR, true;
}

/// `{ dt with date := f dt.date }`.
fn with_date(dt: &PlainDateTime, f: impl FnOnce(&PlainDate) -> PlainDate) -> PlainDateTime {
    PlainDateTime::mk(f(dt.date()), dt.time().clone())
}

/// `Std.Time.PlainDateTime.addDays dt days`: `{ dt with date := dt.date.addDays days }`.
#[lean_obj::lean_export("Std.Time.PlainDateTime.addDays", boxed)]
pub fn plain_date_time_add_days(dt: PlainDateTime, days: &UnitVal) -> PlainDateTime {
    with_date(&dt, |d| date_plus(d, &units(days, 1, false)))
}

/// `Std.Time.PlainDateTime.subDays dt days`.
#[lean_obj::lean_export("Std.Time.PlainDateTime.subDays", boxed)]
pub fn plain_date_time_sub_days(dt: PlainDateTime, days: &UnitVal) -> PlainDateTime {
    with_date(&dt, |d| date_plus(d, &units(days, 1, true)))
}

/// `Std.Time.PlainDateTime.addWeeks dt weeks`.
#[lean_obj::lean_export("Std.Time.PlainDateTime.addWeeks", boxed)]
pub fn plain_date_time_add_weeks(dt: PlainDateTime, weeks: &UnitVal) -> PlainDateTime {
    with_date(&dt, |d| date_plus(d, &units(weeks, 7, false)))
}

/// `Std.Time.PlainDateTime.subWeeks dt weeks`.
#[lean_obj::lean_export("Std.Time.PlainDateTime.subWeeks", boxed)]
pub fn plain_date_time_sub_weeks(dt: PlainDateTime, weeks: &UnitVal) -> PlainDateTime {
    with_date(&dt, |d| date_plus(d, &units(weeks, 7, true)))
}

/// A date-time `n` units of `unit` nanoseconds later or earlier: `.ofTimestamp (dt.timestamp ± n)
/// dt.rules`.
fn zoned_plus(dt: &DateTime, delta: &Exact) -> DateTime {
    let ts = Timestamp::from_obj(plus(dt.timestamp().as_obj(), delta));
    super::date_time::of_timestamp(ts, dt.rules().clone())
}

macro_rules! zoned_shifts {
    ($($(#[$doc:meta])* $name:ident = $unit:expr, $sub:expr;)*) => {
        $(
            $(#[$doc])*
            pub fn $name(dt: DateTime, n: &UnitVal) -> DateTime {
                zoned_plus(&dt, &units(n, $unit, $sub))
            }
        )*
    };
}

zoned_shifts! {
    /// `Std.Time.DateTime.addNanoseconds dt n`: `.ofTimestamp (dt.timestamp + n) dt.rules`.
    #[lean_obj::lean_export("Std.Time.DateTime.addNanoseconds", boxed)] date_time_add_nanoseconds = NANOSECOND, false;
    /// `Std.Time.DateTime.subNanoseconds dt n`.
    #[lean_obj::lean_export("Std.Time.DateTime.subNanoseconds", boxed)] date_time_sub_nanoseconds = NANOSECOND, true;
    /// `Std.Time.DateTime.addMilliseconds dt ms`.
    #[lean_obj::lean_export("Std.Time.DateTime.addMilliseconds", boxed)] date_time_add_milliseconds = MILLISECOND, false;
    /// `Std.Time.DateTime.subMilliseconds dt ms`.
    #[lean_obj::lean_export("Std.Time.DateTime.subMilliseconds", boxed)] date_time_sub_milliseconds = MILLISECOND, true;
    /// `Std.Time.DateTime.addSeconds dt s`.
    #[lean_obj::lean_export("Std.Time.DateTime.addSeconds", boxed)] date_time_add_seconds = SECOND, false;
    /// `Std.Time.DateTime.subSeconds dt s`.
    #[lean_obj::lean_export("Std.Time.DateTime.subSeconds", boxed)] date_time_sub_seconds = SECOND, true;
    /// `Std.Time.DateTime.addMinutes dt m`.
    #[lean_obj::lean_export("Std.Time.DateTime.addMinutes", boxed)] date_time_add_minutes = MINUTE, false;
    /// `Std.Time.DateTime.subMinutes dt m`.
    #[lean_obj::lean_export("Std.Time.DateTime.subMinutes", boxed)] date_time_sub_minutes = MINUTE, true;
    /// `Std.Time.DateTime.addHours dt h`.
    #[lean_obj::lean_export("Std.Time.DateTime.addHours", boxed)] date_time_add_hours = HOUR, false;
    /// `Std.Time.DateTime.subHours dt h`.
    #[lean_obj::lean_export("Std.Time.DateTime.subHours", boxed)] date_time_sub_hours = HOUR, true;
    /// `Std.Time.DateTime.addDays dt d`.
    #[lean_obj::lean_export("Std.Time.DateTime.addDays", boxed)] date_time_add_days = DAY, false;
    /// `Std.Time.DateTime.subDays dt d`.
    #[lean_obj::lean_export("Std.Time.DateTime.subDays", boxed)] date_time_sub_days = DAY, true;
    /// `Std.Time.DateTime.addWeeks dt w`.
    #[lean_obj::lean_export("Std.Time.DateTime.addWeeks", boxed)] date_time_add_weeks = WEEK, false;
    /// `Std.Time.DateTime.subWeeks dt w`.
    #[lean_obj::lean_export("Std.Time.DateTime.subWeeks", boxed)] date_time_sub_weeks = WEEK, true;
}

macro_rules! conversions {
    ($($(#[$doc:meta])* $name:ident = $factor:expr;)*) => {
        $(
            $(#[$doc])*
            pub fn $name(n: &UnitVal) -> UnitVal {
                UnitVal::from_obj(Int::cast_ref(n.as_obj()).mul(&Int::from_i64($factor)).into_obj())
            }
        )*
    };
}

conversions! {
    /// `Std.Time.Day.Offset.toSeconds days`: `days.mul 86400`.
    #[lean_obj::lean_export("Std.Time.Day.Offset.toSeconds", boxed)] day_offset_to_seconds = 86_400;
    /// `Std.Time.Week.Offset.toDays weeks`: `weeks.mul 7`.
    #[lean_obj::lean_export("Std.Time.Week.Offset.toDays", boxed)] week_offset_to_days = 7;
    /// `Std.Time.Hour.Offset.toSeconds hours`: `hours.mul 3600`.
    #[lean_obj::lean_export("Std.Time.Hour.Offset.toSeconds", boxed)] hour_offset_to_seconds = 3_600;
    /// `Std.Time.Minute.Offset.toSeconds minutes`: `minutes.mul 60`.
    #[lean_obj::lean_export("Std.Time.Minute.Offset.toSeconds", boxed)] minute_offset_to_seconds = 60;
}

compares! {
    /// `Std.Time.Weekday.instOrdOrdinal`'s `compare` (`Bounded.LE 1 7`'s).
    #[lean_obj::lean_export("Std.Time.Weekday.instOrdOrdinal._aux_1", boxed, ret_repr = u8)] weekday_ordinal_compare;
}

/// `Std.Time.Second.instOrdOrdinal`'s `compare` (`Bounded.LE 0 _`'s, whatever `leap`).
#[lean_obj::lean_export("Std.Time.Second.instOrdOrdinal._aux_1", boxed, red_arg(x1 borrowed, x2 borrowed), red_arg_boxed, ret_repr = u8)]
pub fn second_ordinal_compare(_leap: bool, a: &Obj, b: &Obj) -> Ordering {
    compare(Int::cast_ref(a), Int::cast_ref(b))
}

/// `Std.Time.Weekday.toOrdinal day`: Monday 1 … Sunday 7.
#[lean_obj::lean_export("Std.Time.Weekday.toOrdinal", boxed, repr(x0 = u8))]
pub fn weekday_to_ordinal(day: lean_types::lean_std::time::date::unit::weekday::Weekday) -> Obj {
    Int::from_i64(day as i64 + 1).into_obj()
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
        let civil = |days: i64| civil_from_days(&days.into());
        assert_eq!(civil(0), (1970.into(), 1, 1));
        assert_eq!(civil(-1), (1969.into(), 12, 31));
        assert_eq!(civil(11_016), (2000.into(), 2, 29));
        for days in [-800_000i64, -1, 0, 59, 365, 11_016, 20_000, 800_000] {
<<<<<<< branch
            let (y, m, d) = civil_from_days(days.into());
            assert_eq!(
                super::super::format::to_epoch_day(y as i64, m as i64, d as i64),
                days
            );
||||||| base
            let (y, m, d) = civil_from_days(days);
            assert_eq!(super::super::format::to_epoch_day(y, m, d), days);
=======
            let (y, m, d) = civil(days);
            assert!(super::super::format::to_epoch_day(&y, m, d) == days);
>>>>>>> main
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

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj};
    lean_obj::import! {
        fn f_l_std_time_second_instofnatordinal(a0: u8, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Std_Time_Second_instOfNatOrdinal";
        fn f_lean_int_add(a0: &lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "lean_int_add";
        fn f_lean_int_emod(a0: &lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "lean_int_emod";
        fn f_lean_int_sub(a0: &lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "lean_int_sub";
        fn f_lean_mk_thunk(a0: lean_obj::Obj) -> lean_obj::Obj = "lean_mk_thunk";
        fn f_lean_nat_to_int(a0: lean_obj::Obj) -> lean_obj::Obj = "lean_nat_to_int";
        pap fn p_l_comparelex_boxed_4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::closure::Closure = "l_compareLex___boxed" / 6;
        pap fn p_l_compareon_boxed_4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::closure::Closure = "l_compareOn___boxed" / 6;
        pap fn p_l_function_comp_5(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj, a4: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Function_comp" / 6;
        pap fn p_l_std_time_datetime_adddays_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_DateTime_addDays___boxed" / 2;
        pap fn p_l_std_time_datetime_addhours_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_DateTime_addHours___boxed" / 2;
        pap fn p_l_std_time_datetime_addmilliseconds_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_DateTime_addMilliseconds___boxed" / 2;
        pap fn p_l_std_time_datetime_addminutes_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_DateTime_addMinutes___boxed" / 2;
        pap fn p_l_std_time_datetime_addnanoseconds_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_DateTime_addNanoseconds___boxed" / 2;
        pap fn p_l_std_time_datetime_addseconds_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_DateTime_addSeconds___boxed" / 2;
        pap fn p_l_std_time_datetime_addweeks_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_DateTime_addWeeks___boxed" / 2;
        pap fn p_l_std_time_datetime_insthaddduration_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_DateTime_instHAddDuration___lam__0___boxed" / 2;
        pap fn p_l_std_time_datetime_insthsubduration_1_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_DateTime_instHSubDuration__1___lam__0___boxed" / 2;
        pap fn p_l_std_time_datetime_insthsubduration_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_DateTime_instHSubDuration___lam__0___boxed" / 2;
        pap fn p_l_std_time_datetime_subdays_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_DateTime_subDays___boxed" / 2;
        pap fn p_l_std_time_datetime_subhours_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_DateTime_subHours___boxed" / 2;
        pap fn p_l_std_time_datetime_submilliseconds_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_DateTime_subMilliseconds___boxed" / 2;
        pap fn p_l_std_time_datetime_subminutes_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_DateTime_subMinutes___boxed" / 2;
        pap fn p_l_std_time_datetime_subnanoseconds_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_DateTime_subNanoseconds___boxed" / 2;
        pap fn p_l_std_time_datetime_subseconds_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_DateTime_subSeconds___boxed" / 2;
        pap fn p_l_std_time_datetime_subweeks_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_DateTime_subWeeks___boxed" / 2;
        pap fn p_l_std_time_day_instordordinal_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Day_instOrdOrdinal___aux__1___boxed" / 2;
        pap fn p_l_std_time_day_offset_toseconds_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Day_Offset_toSeconds___boxed" / 1;
        pap fn p_l_std_time_duration_add_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Duration_add___boxed" / 2;
        pap fn p_l_std_time_duration_adddays_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Duration_addDays___boxed" / 2;
        pap fn p_l_std_time_duration_addhours_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Duration_addHours___boxed" / 2;
        pap fn p_l_std_time_duration_addmilliseconds_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Duration_addMilliseconds___boxed" / 2;
        pap fn p_l_std_time_duration_addminutes_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Duration_addMinutes___boxed" / 2;
        pap fn p_l_std_time_duration_addnanoseconds_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Duration_addNanoseconds___boxed" / 2;
        pap fn p_l_std_time_duration_addseconds_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Duration_addSeconds___boxed" / 2;
        pap fn p_l_std_time_duration_addweeks_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Duration_addWeeks___boxed" / 2;
        pap fn p_l_std_time_duration_insthaddplaintime_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Duration_instHAddPlainTime___lam__0___boxed" / 2;
        pap fn p_l_std_time_duration_insthdivint_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Duration_instHDivInt___lam__0___boxed" / 2;
        pap fn p_l_std_time_duration_insthdivnat_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Duration_instHDivNat___lam__0___boxed" / 2;
        pap fn p_l_std_time_duration_insthmulint_1_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Duration_instHMulInt__1___lam__0___boxed" / 2;
        pap fn p_l_std_time_duration_insthmulint_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Duration_instHMulInt___lam__0___boxed" / 2;
        pap fn p_l_std_time_duration_insthmulnat_1_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Duration_instHMulNat__1___lam__0___boxed" / 2;
        pap fn p_l_std_time_duration_insthmulnat_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Duration_instHMulNat___lam__0___boxed" / 2;
        pap fn p_l_std_time_duration_insthsubplaintime_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Duration_instHSubPlainTime___lam__0___boxed" / 2;
        pap fn p_l_std_time_duration_ofnanoseconds_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Duration_ofNanoseconds___boxed" / 1;
        pap fn p_l_std_time_duration_ofseconds_0() -> lean_obj::closure::Closure = "l_Std_Time_Duration_ofSeconds" / 1;
        pap fn p_l_std_time_duration_sub_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Duration_sub___boxed" / 2;
        pap fn p_l_std_time_duration_subdays_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Duration_subDays___boxed" / 2;
        pap fn p_l_std_time_duration_subhours_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Duration_subHours___boxed" / 2;
        pap fn p_l_std_time_duration_submilliseconds_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Duration_subMilliseconds___boxed" / 2;
        pap fn p_l_std_time_duration_subminutes_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Duration_subMinutes___boxed" / 2;
        pap fn p_l_std_time_duration_subnanoseconds_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Duration_subNanoseconds___boxed" / 2;
        pap fn p_l_std_time_duration_subseconds_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Duration_subSeconds___boxed" / 2;
        pap fn p_l_std_time_duration_subweeks_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Duration_subWeeks___boxed" / 2;
        pap fn p_l_std_time_hour_instordordinal_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Hour_instOrdOrdinal___aux__1___boxed" / 2;
        pap fn p_l_std_time_hour_offset_toseconds_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Hour_Offset_toSeconds___boxed" / 1;
        pap fn p_l_std_time_instinhabiteddatetime_private_1_lam_0_0() -> lean_obj::closure::Closure = "l_Std_Time_instInhabitedDateTime___private__1___lam__0" / 1;
        pap fn p_l_std_time_instordduration_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instOrdDuration___lam__0___boxed" / 1;
        pap fn p_l_std_time_instordduration_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instOrdDuration___lam__1___boxed" / 1;
        pap fn p_l_std_time_instordplaindate_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instOrdPlainDate___lam__0___boxed" / 1;
        pap fn p_l_std_time_instordplaindate_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instOrdPlainDate___lam__1___boxed" / 1;
        pap fn p_l_std_time_instordplaindate_lam_2_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instOrdPlainDate___lam__2___boxed" / 1;
        pap fn p_l_std_time_instordplaindatetime_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instOrdPlainDateTime___lam__0___boxed" / 1;
        pap fn p_l_std_time_instordplaindatetime_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instOrdPlainDateTime___lam__1___boxed" / 1;
        pap fn p_l_std_time_instordplaintime_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instOrdPlainTime___lam__0___boxed" / 1;
        pap fn p_l_std_time_instordplaintime_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instOrdPlainTime___lam__1___boxed" / 1;
        pap fn p_l_std_time_instordplaintime_lam_2_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instOrdPlainTime___lam__2___boxed" / 1;
        pap fn p_l_std_time_instordplaintime_lam_3_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instOrdPlainTime___lam__3___boxed" / 1;
        pap fn p_l_std_time_instordtimestamp_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instOrdTimestamp___lam__0___boxed" / 1;
        pap fn p_l_std_time_instordwalltime_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instOrdWallTime___lam__0___boxed" / 1;
        pap fn p_l_std_time_instreprduration_1_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instReprDuration__1___lam__0___boxed" / 2;
        pap fn p_l_std_time_instreprtimestamp_1_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instReprTimestamp__1___lam__0___boxed" / 2;
        pap fn p_l_std_time_instreprwalltime_1_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instReprWallTime__1___lam__0___boxed" / 2;
        pap fn p_l_std_time_insttostringduration_lam_0_0() -> lean_obj::closure::Closure = "l_Std_Time_instToStringDuration___lam__0" / 1;
        pap fn p_l_std_time_insttostringtimestamp_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instToStringTimestamp___lam__0___boxed" / 1;
        pap fn p_l_std_time_insttostringwalltime_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instToStringWallTime___lam__0___boxed" / 1;
        pap fn p_l_std_time_minute_instordordinal_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Minute_instOrdOrdinal___aux__1___boxed" / 2;
        pap fn p_l_std_time_minute_offset_toseconds_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Minute_Offset_toSeconds___boxed" / 1;
        pap fn p_l_std_time_month_instordordinal_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Month_instOrdOrdinal___aux__1___boxed" / 2;
        pap fn p_l_std_time_nanosecond_instordordinal_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Nanosecond_instOrdOrdinal___aux__1___boxed" / 2;
        pap fn p_l_std_time_nanosecond_instordspan_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Nanosecond_instOrdSpan___aux__1___boxed" / 2;
        pap fn p_l_std_time_plaindate_adddays_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_PlainDate_addDays___boxed" / 2;
        pap fn p_l_std_time_plaindate_addweeks_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_PlainDate_addWeeks___boxed" / 2;
        pap fn p_l_std_time_plaindate_insthsubduration_lam_0_0() -> lean_obj::closure::Closure = "l_Std_Time_PlainDate_instHSubDuration___lam__0" / 2;
        pap fn p_l_std_time_plaindate_subdays_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_PlainDate_subDays___boxed" / 2;
        pap fn p_l_std_time_plaindate_subweeks_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_PlainDate_subWeeks___boxed" / 2;
        pap fn p_l_std_time_plaindatetime_adddays_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_PlainDateTime_addDays___boxed" / 2;
        pap fn p_l_std_time_plaindatetime_addhours_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_PlainDateTime_addHours___boxed" / 2;
        pap fn p_l_std_time_plaindatetime_addmilliseconds_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_PlainDateTime_addMilliseconds___boxed" / 2;
        pap fn p_l_std_time_plaindatetime_addminutes_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_PlainDateTime_addMinutes___boxed" / 2;
        pap fn p_l_std_time_plaindatetime_addnanoseconds_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_PlainDateTime_addNanoseconds___boxed" / 2;
        pap fn p_l_std_time_plaindatetime_addseconds_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_PlainDateTime_addSeconds___boxed" / 2;
        pap fn p_l_std_time_plaindatetime_addweeks_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_PlainDateTime_addWeeks___boxed" / 2;
        pap fn p_l_std_time_plaindatetime_insthaddduration_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_PlainDateTime_instHAddDuration___lam__0___boxed" / 2;
        pap fn p_l_std_time_plaindatetime_insthsubduration_lam_0_0() -> lean_obj::closure::Closure = "l_Std_Time_PlainDateTime_instHSubDuration___lam__0" / 2;
        pap fn p_l_std_time_plaindatetime_subdays_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_PlainDateTime_subDays___boxed" / 2;
        pap fn p_l_std_time_plaindatetime_subhours_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_PlainDateTime_subHours___boxed" / 2;
        pap fn p_l_std_time_plaindatetime_submilliseconds_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_PlainDateTime_subMilliseconds___boxed" / 2;
        pap fn p_l_std_time_plaindatetime_subminutes_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_PlainDateTime_subMinutes___boxed" / 2;
        pap fn p_l_std_time_plaindatetime_subnanoseconds_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_PlainDateTime_subNanoseconds___boxed" / 2;
        pap fn p_l_std_time_plaindatetime_subseconds_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_PlainDateTime_subSeconds___boxed" / 2;
        pap fn p_l_std_time_plaindatetime_subweeks_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_PlainDateTime_subWeeks___boxed" / 2;
        pap fn p_l_std_time_plaintime_addhours_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_PlainTime_addHours___boxed" / 2;
        pap fn p_l_std_time_plaintime_addmilliseconds_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_PlainTime_addMilliseconds___boxed" / 2;
        pap fn p_l_std_time_plaintime_addminutes_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_PlainTime_addMinutes___boxed" / 2;
        pap fn p_l_std_time_plaintime_addnanoseconds_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_PlainTime_addNanoseconds___boxed" / 2;
        pap fn p_l_std_time_plaintime_addseconds_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_PlainTime_addSeconds___boxed" / 2;
        pap fn p_l_std_time_plaintime_subhours_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_PlainTime_subHours___boxed" / 2;
        pap fn p_l_std_time_plaintime_submilliseconds_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_PlainTime_subMilliseconds___boxed" / 2;
        pap fn p_l_std_time_plaintime_subminutes_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_PlainTime_subMinutes___boxed" / 2;
        pap fn p_l_std_time_plaintime_subnanoseconds_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_PlainTime_subNanoseconds___boxed" / 2;
        pap fn p_l_std_time_plaintime_subseconds_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_PlainTime_subSeconds___boxed" / 2;
        pap fn p_l_std_time_second_instordoffset_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Second_instOrdOffset___aux__1___boxed" / 2;
        pap fn p_l_std_time_second_instordordinal_aux_1_boxed_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Std_Time_Second_instOrdOrdinal___aux__1___boxed" / 3;
        pap fn p_l_std_time_timestamp_adddays_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Timestamp_addDays___boxed" / 2;
        pap fn p_l_std_time_timestamp_addduration_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Timestamp_addDuration___boxed" / 2;
        pap fn p_l_std_time_timestamp_addhours_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Timestamp_addHours___boxed" / 2;
        pap fn p_l_std_time_timestamp_addmilliseconds_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Timestamp_addMilliseconds___boxed" / 2;
        pap fn p_l_std_time_timestamp_addminutes_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Timestamp_addMinutes___boxed" / 2;
        pap fn p_l_std_time_timestamp_addnanoseconds_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Timestamp_addNanoseconds___boxed" / 2;
        pap fn p_l_std_time_timestamp_addseconds_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Timestamp_addSeconds___boxed" / 2;
        pap fn p_l_std_time_timestamp_addweeks_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Timestamp_addWeeks___boxed" / 2;
        pap fn p_l_std_time_timestamp_insthsubduration_1_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Timestamp_instHSubDuration__1___lam__0___boxed" / 2;
        pap fn p_l_std_time_timestamp_subdays_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Timestamp_subDays___boxed" / 2;
        pap fn p_l_std_time_timestamp_subduration_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Timestamp_subDuration___boxed" / 2;
        pap fn p_l_std_time_timestamp_subhours_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Timestamp_subHours___boxed" / 2;
        pap fn p_l_std_time_timestamp_submilliseconds_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Timestamp_subMilliseconds___boxed" / 2;
        pap fn p_l_std_time_timestamp_subminutes_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Timestamp_subMinutes___boxed" / 2;
        pap fn p_l_std_time_timestamp_subnanoseconds_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Timestamp_subNanoseconds___boxed" / 2;
        pap fn p_l_std_time_timestamp_subseconds_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Timestamp_subSeconds___boxed" / 2;
        pap fn p_l_std_time_timestamp_subweeks_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Timestamp_subWeeks___boxed" / 2;
        pap fn p_l_std_time_walltime_adddays_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_WallTime_addDays___boxed" / 2;
        pap fn p_l_std_time_walltime_addduration_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_WallTime_addDuration___boxed" / 2;
        pap fn p_l_std_time_walltime_addhours_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_WallTime_addHours___boxed" / 2;
        pap fn p_l_std_time_walltime_addmilliseconds_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_WallTime_addMilliseconds___boxed" / 2;
        pap fn p_l_std_time_walltime_addminutes_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_WallTime_addMinutes___boxed" / 2;
        pap fn p_l_std_time_walltime_addnanoseconds_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_WallTime_addNanoseconds___boxed" / 2;
        pap fn p_l_std_time_walltime_addseconds_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_WallTime_addSeconds___boxed" / 2;
        pap fn p_l_std_time_walltime_addweeks_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_WallTime_addWeeks___boxed" / 2;
        pap fn p_l_std_time_walltime_insthsubduration_1_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_WallTime_instHSubDuration__1___lam__0___boxed" / 2;
        pap fn p_l_std_time_walltime_subdays_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_WallTime_subDays___boxed" / 2;
        pap fn p_l_std_time_walltime_subduration_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_WallTime_subDuration___boxed" / 2;
        pap fn p_l_std_time_walltime_subhours_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_WallTime_subHours___boxed" / 2;
        pap fn p_l_std_time_walltime_submilliseconds_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_WallTime_subMilliseconds___boxed" / 2;
        pap fn p_l_std_time_walltime_subminutes_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_WallTime_subMinutes___boxed" / 2;
        pap fn p_l_std_time_walltime_subnanoseconds_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_WallTime_subNanoseconds___boxed" / 2;
        pap fn p_l_std_time_walltime_subseconds_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_WallTime_subSeconds___boxed" / 2;
        pap fn p_l_std_time_walltime_subweeks_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_WallTime_subWeeks___boxed" / 2;
        pap fn p_l_std_time_week_offset_todays_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Week_Offset_toDays___boxed" / 1;
        pap fn p_l_std_time_weekday_instordordinal_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Weekday_instOrdOrdinal___aux__1___boxed" / 2;
        pap fn p_l_std_time_weekday_instreprordinal_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Weekday_instReprOrdinal___lam__0___boxed" / 2;
        pap fn p_l_std_time_weekday_toordinal_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Weekday_toOrdinal___boxed" / 1;
        pap fn p_l_std_time_year_instordoffset_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Year_instOrdOffset___aux__1___boxed" / 2;
    }
    lean_obj::global! {
        pub static G_L_STD_TIME_INSTINHABITEDTIMESTAMP_DEFAULT: lean_obj::Obj = "l_Std_Time_instInhabitedTimestamp_default";
        pub static G_L_STD_TIME_INSTINHABITEDTIMEZONE_DEFAULT: lean_obj::Obj = "l_Std_Time_instInhabitedTimeZone_default";
        pub static G_L_STD_TIME_INSTORDDURATION: lean_obj::Obj = "l_Std_Time_instOrdDuration";
        pub static G_L_STD_TIME_INSTORDPLAINDATE: lean_obj::Obj = "l_Std_Time_instOrdPlainDate";
        pub static G_L_STD_TIME_INSTORDPLAINTIME: lean_obj::Obj = "l_Std_Time_instOrdPlainTime";
        pub static G_L_STD_TIME_TIMEZONE_INSTINHABITEDZONERULES_DEFAULT: lean_obj::Obj = "l_Std_Time_TimeZone_instInhabitedZoneRules_default";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.DateTime.instHAddDuration", module = "Std.Time.DateTime")] pub c_l_std_time_datetime_insthaddduration "Std.Time.DateTime.instHAddDuration" = { obj(p_l_std_time_datetime_insthaddduration_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.DateTime.instHAddOffset", module = "Std.Time.DateTime")] pub c_l_std_time_datetime_insthaddoffset "Std.Time.DateTime.instHAddOffset" = { obj(p_l_std_time_datetime_adddays_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.DateTime.instHAddOffset_1", module = "Std.Time.DateTime")] pub c_l_std_time_datetime_insthaddoffset_1 "Std.Time.DateTime.instHAddOffset_1" = { obj(p_l_std_time_datetime_addweeks_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.DateTime.instHAddOffset_2", module = "Std.Time.DateTime")] pub c_l_std_time_datetime_insthaddoffset_2 "Std.Time.DateTime.instHAddOffset_2" = { obj(p_l_std_time_datetime_addhours_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.DateTime.instHAddOffset_3", module = "Std.Time.DateTime")] pub c_l_std_time_datetime_insthaddoffset_3 "Std.Time.DateTime.instHAddOffset_3" = { obj(p_l_std_time_datetime_addminutes_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.DateTime.instHAddOffset_4", module = "Std.Time.DateTime")] pub c_l_std_time_datetime_insthaddoffset_4 "Std.Time.DateTime.instHAddOffset_4" = { obj(p_l_std_time_datetime_addseconds_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.DateTime.instHAddOffset_5", module = "Std.Time.DateTime")] pub c_l_std_time_datetime_insthaddoffset_5 "Std.Time.DateTime.instHAddOffset_5" = { obj(p_l_std_time_datetime_addmilliseconds_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.DateTime.instHAddOffset_6", module = "Std.Time.DateTime")] pub c_l_std_time_datetime_insthaddoffset_6 "Std.Time.DateTime.instHAddOffset_6" = { obj(p_l_std_time_datetime_addnanoseconds_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.DateTime.instHSubDuration", module = "Std.Time.DateTime")] pub c_l_std_time_datetime_insthsubduration "Std.Time.DateTime.instHSubDuration" = { obj(p_l_std_time_datetime_insthsubduration_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.DateTime.instHSubDuration_1", module = "Std.Time.DateTime")] pub c_l_std_time_datetime_insthsubduration_1 "Std.Time.DateTime.instHSubDuration_1" = { obj(p_l_std_time_datetime_insthsubduration_1_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.DateTime.instHSubOffset", module = "Std.Time.DateTime")] pub c_l_std_time_datetime_insthsuboffset "Std.Time.DateTime.instHSubOffset" = { obj(p_l_std_time_datetime_subdays_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.DateTime.instHSubOffset_1", module = "Std.Time.DateTime")] pub c_l_std_time_datetime_insthsuboffset_1 "Std.Time.DateTime.instHSubOffset_1" = { obj(p_l_std_time_datetime_subweeks_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.DateTime.instHSubOffset_2", module = "Std.Time.DateTime")] pub c_l_std_time_datetime_insthsuboffset_2 "Std.Time.DateTime.instHSubOffset_2" = { obj(p_l_std_time_datetime_subhours_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.DateTime.instHSubOffset_3", module = "Std.Time.DateTime")] pub c_l_std_time_datetime_insthsuboffset_3 "Std.Time.DateTime.instHSubOffset_3" = { obj(p_l_std_time_datetime_subminutes_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.DateTime.instHSubOffset_4", module = "Std.Time.DateTime")] pub c_l_std_time_datetime_insthsuboffset_4 "Std.Time.DateTime.instHSubOffset_4" = { obj(p_l_std_time_datetime_subseconds_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.DateTime.instHSubOffset_5", module = "Std.Time.DateTime")] pub c_l_std_time_datetime_insthsuboffset_5 "Std.Time.DateTime.instHSubOffset_5" = { obj(p_l_std_time_datetime_submilliseconds_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.DateTime.instHSubOffset_6", module = "Std.Time.DateTime")] pub c_l_std_time_datetime_insthsuboffset_6 "Std.Time.DateTime.instHSubOffset_6" = { obj(p_l_std_time_datetime_subnanoseconds_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Duration.instCoeOffset", module = "Std.Time.Duration")] pub c_l_std_time_duration_instcoeoffset "Std.Time.Duration.instCoeOffset" = { obj(p_l_std_time_duration_ofnanoseconds_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Duration.instCoeOffset_1", module = "Std.Time.Duration")] pub c_l_std_time_duration_instcoeoffset_1 "Std.Time.Duration.instCoeOffset_1" = { c_l_std_time_duration_instcoeoffset_1_closed_0() } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_duration_instcoeoffset_1_closed_0 "Std.Time.Duration.instCoeOffset_1._closed_0" = { obj(p_l_std_time_duration_ofseconds_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Duration.instCoeOffset_2", module = "Std.Time.Duration")] pub c_l_std_time_duration_instcoeoffset_2 "Std.Time.Duration.instCoeOffset_2" = {
        let v7157_x_1 = obj(p_l_std_time_minute_offset_toseconds_boxed_0());
        let v7157_x_2 = c_l_std_time_duration_instcoeoffset_1_closed_0();
        obj(p_l_function_comp_5(boxed(0), boxed(0), boxed(0), v7157_x_2.clone(), v7157_x_1.clone()))
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Duration.instCoeOffset_3", module = "Std.Time.Duration")] pub c_l_std_time_duration_instcoeoffset_3 "Std.Time.Duration.instCoeOffset_3" = {
        let v7159_x_1 = obj(p_l_std_time_hour_offset_toseconds_boxed_0());
        let v7159_x_2 = c_l_std_time_duration_instcoeoffset_1_closed_0();
        obj(p_l_function_comp_5(boxed(0), boxed(0), boxed(0), v7159_x_2.clone(), v7159_x_1.clone()))
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Duration.instCoeOffset_4", module = "Std.Time.Duration")] pub c_l_std_time_duration_instcoeoffset_4 "Std.Time.Duration.instCoeOffset_4" = {
        let v7161_x_1 = obj(p_l_std_time_week_offset_todays_boxed_0());
        let v7161_x_2 = c_l_std_time_duration_instcoeoffset_4_closed_0();
        let v7162_x_1 = obj(p_l_function_comp_5(boxed(0), boxed(0), boxed(0), v7161_x_2.clone(), v7161_x_1.clone()));
        let v7162_x_2 = c_l_std_time_duration_instcoeoffset_1_closed_0();
        obj(p_l_function_comp_5(boxed(0), boxed(0), boxed(0), v7162_x_2.clone(), v7162_x_1.clone()))
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_duration_instcoeoffset_4_closed_0 "Std.Time.Duration.instCoeOffset_4._closed_0" = { obj(p_l_std_time_day_offset_toseconds_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Duration.instCoeOffset_5", module = "Std.Time.Duration")] pub c_l_std_time_duration_instcoeoffset_5 "Std.Time.Duration.instCoeOffset_5" = {
        let v7163_x_1 = c_l_std_time_duration_instcoeoffset_4_closed_0();
        let v7163_x_2 = c_l_std_time_duration_instcoeoffset_1_closed_0();
        obj(p_l_function_comp_5(boxed(0), boxed(0), boxed(0), v7163_x_2.clone(), v7163_x_1.clone()))
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Duration.instHAdd", module = "Std.Time.Duration")] pub c_l_std_time_duration_insthadd "Std.Time.Duration.instHAdd" = { obj(p_l_std_time_duration_add_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Duration.instHAddOffset", module = "Std.Time.Duration")] pub c_l_std_time_duration_insthaddoffset "Std.Time.Duration.instHAddOffset" = { obj(p_l_std_time_duration_adddays_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Duration.instHAddOffset_1", module = "Std.Time.Duration")] pub c_l_std_time_duration_insthaddoffset_1 "Std.Time.Duration.instHAddOffset_1" = { obj(p_l_std_time_duration_addweeks_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Duration.instHAddOffset_2", module = "Std.Time.Duration")] pub c_l_std_time_duration_insthaddoffset_2 "Std.Time.Duration.instHAddOffset_2" = { obj(p_l_std_time_duration_addhours_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Duration.instHAddOffset_3", module = "Std.Time.Duration")] pub c_l_std_time_duration_insthaddoffset_3 "Std.Time.Duration.instHAddOffset_3" = { obj(p_l_std_time_duration_addminutes_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Duration.instHAddOffset_4", module = "Std.Time.Duration")] pub c_l_std_time_duration_insthaddoffset_4 "Std.Time.Duration.instHAddOffset_4" = { obj(p_l_std_time_duration_addseconds_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Duration.instHAddOffset_5", module = "Std.Time.Duration")] pub c_l_std_time_duration_insthaddoffset_5 "Std.Time.Duration.instHAddOffset_5" = { obj(p_l_std_time_duration_addnanoseconds_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Duration.instHAddOffset_6", module = "Std.Time.Duration")] pub c_l_std_time_duration_insthaddoffset_6 "Std.Time.Duration.instHAddOffset_6" = { obj(p_l_std_time_duration_addmilliseconds_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Duration.instHAddPlainTime", module = "Std.Time.Duration")] pub c_l_std_time_duration_insthaddplaintime "Std.Time.Duration.instHAddPlainTime" = { obj(p_l_std_time_duration_insthaddplaintime_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Duration.instHDivInt", module = "Std.Time.Duration")] pub c_l_std_time_duration_insthdivint "Std.Time.Duration.instHDivInt" = { obj(p_l_std_time_duration_insthdivint_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Duration.instHDivNat", module = "Std.Time.Duration")] pub c_l_std_time_duration_insthdivnat "Std.Time.Duration.instHDivNat" = { obj(p_l_std_time_duration_insthdivnat_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Duration.instHMulInt", module = "Std.Time.Duration")] pub c_l_std_time_duration_insthmulint "Std.Time.Duration.instHMulInt" = { obj(p_l_std_time_duration_insthmulint_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Duration.instHMulInt_1", module = "Std.Time.Duration")] pub c_l_std_time_duration_insthmulint_1 "Std.Time.Duration.instHMulInt_1" = { obj(p_l_std_time_duration_insthmulint_1_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Duration.instHMulNat", module = "Std.Time.Duration")] pub c_l_std_time_duration_insthmulnat "Std.Time.Duration.instHMulNat" = { obj(p_l_std_time_duration_insthmulnat_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Duration.instHMulNat_1", module = "Std.Time.Duration")] pub c_l_std_time_duration_insthmulnat_1 "Std.Time.Duration.instHMulNat_1" = { obj(p_l_std_time_duration_insthmulnat_1_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Duration.instHSub", module = "Std.Time.Duration")] pub c_l_std_time_duration_insthsub "Std.Time.Duration.instHSub" = { obj(p_l_std_time_duration_sub_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Duration.instHSubOffset", module = "Std.Time.Duration")] pub c_l_std_time_duration_insthsuboffset "Std.Time.Duration.instHSubOffset" = { obj(p_l_std_time_duration_subdays_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Duration.instHSubOffset_1", module = "Std.Time.Duration")] pub c_l_std_time_duration_insthsuboffset_1 "Std.Time.Duration.instHSubOffset_1" = { obj(p_l_std_time_duration_subweeks_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Duration.instHSubOffset_2", module = "Std.Time.Duration")] pub c_l_std_time_duration_insthsuboffset_2 "Std.Time.Duration.instHSubOffset_2" = { obj(p_l_std_time_duration_subhours_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Duration.instHSubOffset_3", module = "Std.Time.Duration")] pub c_l_std_time_duration_insthsuboffset_3 "Std.Time.Duration.instHSubOffset_3" = { obj(p_l_std_time_duration_subminutes_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Duration.instHSubOffset_4", module = "Std.Time.Duration")] pub c_l_std_time_duration_insthsuboffset_4 "Std.Time.Duration.instHSubOffset_4" = { obj(p_l_std_time_duration_subseconds_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Duration.instHSubOffset_5", module = "Std.Time.Duration")] pub c_l_std_time_duration_insthsuboffset_5 "Std.Time.Duration.instHSubOffset_5" = { obj(p_l_std_time_duration_subnanoseconds_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Duration.instHSubOffset_6", module = "Std.Time.Duration")] pub c_l_std_time_duration_insthsuboffset_6 "Std.Time.Duration.instHSubOffset_6" = { obj(p_l_std_time_duration_submilliseconds_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Duration.instHSubPlainTime", module = "Std.Time.Duration")] pub c_l_std_time_duration_insthsubplaintime "Std.Time.Duration.instHSubPlainTime" = { obj(p_l_std_time_duration_insthsubplaintime_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Duration.instLE", module = "Std.Time.Duration")] pub c_l_std_time_duration_instle "Std.Time.Duration.instLE" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Duration.instLT", module = "Std.Time.Duration")] pub c_l_std_time_duration_instlt "Std.Time.Duration.instLT" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instInhabitedDateTime", module = "Std.Time.DateTime")] pub c_l_std_time_instinhabiteddatetime "Std.Time.instInhabitedDateTime" = { c_l_std_time_instinhabiteddatetime_private_1_closed_2() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instInhabitedDateTime._private_1", module = "Std.Time.DateTime")] pub c_l_std_time_instinhabiteddatetime_private_1 "Std.Time.instInhabitedDateTime._private_1" = { c_l_std_time_instinhabiteddatetime_private_1_closed_2() } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_instinhabiteddatetime_private_1_closed_2 "Std.Time.instInhabitedDateTime._private_1._closed_2" = {
        let x_1 = G_L_STD_TIME_INSTINHABITEDTIMEZONE_DEFAULT.get().clone();
        let x_2 = G_L_STD_TIME_TIMEZONE_INSTINHABITEDZONERULES_DEFAULT.get().clone();
        let x_3 = G_L_STD_TIME_INSTINHABITEDTIMESTAMP_DEFAULT.get().clone();
        let v7510_x_1 = obj(p_l_std_time_instinhabiteddatetime_private_1_lam_0_0());
        let x_4 = f_lean_mk_thunk(v7510_x_1.clone());
        ctor(0, [x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instInhabitedDuration", module = "Std.Time.Duration")] pub c_l_std_time_instinhabitedduration "Std.Time.instInhabitedDuration" = {
        let v7511_x_1 = nat(0);
        let v7512_x_1 = f_lean_nat_to_int(v7511_x_1.clone());
        ctor(0, [v7512_x_1.clone(), v7512_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instInhabitedPlainDate", module = "Std.Time.Date.PlainDate")] pub c_l_std_time_instinhabitedplaindate "Std.Time.instInhabitedPlainDate" = {
        let v7521_x_1 = c_l_std_time_instinhabitedplaindate_closed_17();
        let v7521_x_2 = c_l_std_time_instinhabitedplaindate_closed_9();
        let v7521_x_3 = c_l_std_time_instinhabitedplaindate_closed_0();
        ctor(0, [v7521_x_3.clone(), v7521_x_2.clone(), v7521_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_instinhabitedplaindate_closed_0 "Std.Time.instInhabitedPlainDate._closed_0" = { let x_1 = nat(1); f_lean_nat_to_int(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_instinhabitedplaindate_closed_13 "Std.Time.instInhabitedPlainDate._closed_13" = {
        let x_1 = c_l_std_time_instinhabitedplaindate_closed_0();
        let v7517_x_1 = c_l_std_time_instinhabitedplaindate_closed_0();
        let v7515_x_1 = nat(30);
        let v7516_x_1 = f_lean_nat_to_int(v7515_x_1.clone());
        let v7516_x_2 = c_l_std_time_instinhabitedplaindate_closed_0();
        let v7517_x_2 = f_lean_int_add(&v7516_x_2, &v7516_x_1);
        let x_2 = f_lean_int_sub(&v7517_x_2, &v7517_x_1);
        f_lean_int_add(&x_2, &x_1)
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_instinhabitedplaindate_closed_17 "Std.Time.instInhabitedPlainDate._closed_17" = {
        let x_1 = c_l_std_time_instinhabitedplaindate_closed_0();
        let v7520_x_1 = c_l_std_time_instinhabitedplaindate_closed_13();
        let v7519_x_1 = c_l_std_time_instinhabitedplaindate_closed_13();
        let v7518_x_1 = c_l_std_time_instinhabitedplaindate_closed_13();
        let v7518_x_2 = c_l_std_time_instinhabitedplaindate_closed_5();
        let v7519_x_2 = f_lean_int_emod(&v7518_x_2, &v7518_x_1);
        let v7520_x_2 = f_lean_int_add(&v7519_x_2, &v7519_x_1);
        let x_2 = f_lean_int_emod(&v7520_x_2, &v7520_x_1);
        f_lean_int_add(&x_2, &x_1)
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_instinhabitedplaindate_closed_4 "Std.Time.instInhabitedPlainDate._closed_4" = {
        let x_1 = c_l_std_time_instinhabitedplaindate_closed_0();
        let v7523_x_1 = c_l_std_time_instinhabitedplaindate_closed_0();
        let v7514_x_1 = nat(11);
        let v7522_x_1 = f_lean_nat_to_int(v7514_x_1.clone());
        let v7522_x_2 = c_l_std_time_instinhabitedplaindate_closed_0();
        let v7523_x_2 = f_lean_int_add(&v7522_x_2, &v7522_x_1);
        let x_2 = f_lean_int_sub(&v7523_x_2, &v7523_x_1);
        f_lean_int_add(&x_2, &x_1)
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_instinhabitedplaindate_closed_5 "Std.Time.instInhabitedPlainDate._closed_5" = {
        let x_1 = c_l_std_time_instinhabitedplaindate_closed_0();
        f_lean_int_sub(&x_1, &x_1)
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_instinhabitedplaindate_closed_9 "Std.Time.instInhabitedPlainDate._closed_9" = {
        let x_1 = c_l_std_time_instinhabitedplaindate_closed_0();
        let v7526_x_1 = c_l_std_time_instinhabitedplaindate_closed_4();
        let v7525_x_1 = c_l_std_time_instinhabitedplaindate_closed_4();
        let v7524_x_1 = c_l_std_time_instinhabitedplaindate_closed_4();
        let v7524_x_2 = c_l_std_time_instinhabitedplaindate_closed_5();
        let v7525_x_2 = f_lean_int_emod(&v7524_x_2, &v7524_x_1);
        let v7526_x_2 = f_lean_int_add(&v7525_x_2, &v7525_x_1);
        let x_2 = f_lean_int_emod(&v7526_x_2, &v7526_x_1);
        f_lean_int_add(&x_2, &x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instInhabitedPlainDateTime", module = "Std.Time.DateTime.PlainDateTime")] pub c_l_std_time_instinhabitedplaindatetime "Std.Time.instInhabitedPlainDateTime" = { c_l_std_time_instinhabitedplaindatetime_default() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instInhabitedPlainDateTime.default", module = "Std.Time.DateTime.PlainDateTime")] pub c_l_std_time_instinhabitedplaindatetime_default "Std.Time.instInhabitedPlainDateTime.default" = {
        let v7553_x_1 = c_l_std_time_instinhabitedplaindatetime_default_closed_0();
        let v7552_x_1 = nat(0);
        let v7552_x_2 = 1u8;
        let v7553_x_2 = f_l_std_time_second_instofnatordinal(v7552_x_2, v7552_x_1.clone());
        let v7551_x_1 = c_l_std_time_instinhabitedplaindatetime_default_closed_0();
        let v7550_x_1 = c_l_std_time_instinhabitedplaindatetime_default_closed_32();
        let v7549_x_1 = c_l_std_time_instinhabitedplaindatetime_default_closed_32();
        let v7548_x_1 = c_l_std_time_instinhabitedplaindatetime_default_closed_32();
        let v7548_x_2 = c_l_std_time_instinhabitedplaindatetime_default_closed_24();
        let v7549_x_2 = f_lean_int_emod(&v7548_x_2, &v7548_x_1);
        let v7550_x_2 = f_lean_int_add(&v7549_x_2, &v7549_x_1);
        let v7551_x_2 = f_lean_int_emod(&v7550_x_2, &v7550_x_1);
        let v7553_x_3 = f_lean_int_add(&v7551_x_2, &v7551_x_1);
        let v7543_x_1 = c_l_std_time_instinhabitedplaindatetime_default_closed_0();
        let v7542_x_1 = c_l_std_time_instinhabitedplaindatetime_default_closed_23();
        let v7541_x_1 = c_l_std_time_instinhabitedplaindatetime_default_closed_23();
        let v7540_x_1 = c_l_std_time_instinhabitedplaindatetime_default_closed_23();
        let v7540_x_2 = c_l_std_time_instinhabitedplaindatetime_default_closed_24();
        let v7541_x_2 = f_lean_int_emod(&v7540_x_2, &v7540_x_1);
        let v7542_x_2 = f_lean_int_add(&v7541_x_2, &v7541_x_1);
        let v7543_x_2 = f_lean_int_emod(&v7542_x_2, &v7542_x_1);
        let v7553_x_4 = f_lean_int_add(&v7543_x_2, &v7543_x_1);
        let v7554_x_1 = ctor(0, [v7553_x_4.clone(), v7553_x_3.clone(), v7553_x_2.clone(), v7553_x_1.clone()], 0).finish();
        let v7534_x_1 = c_l_std_time_instinhabitedplaindatetime_default_closed_1();
        let v7533_x_1 = c_l_std_time_instinhabitedplaindatetime_default_closed_14();
        let v7532_x_1 = c_l_std_time_instinhabitedplaindatetime_default_closed_14();
        let v7531_x_1 = c_l_std_time_instinhabitedplaindatetime_default_closed_14();
        let v7531_x_2 = c_l_std_time_instinhabitedplaindatetime_default_closed_6();
        let v7532_x_2 = f_lean_int_emod(&v7531_x_2, &v7531_x_1);
        let v7533_x_2 = f_lean_int_add(&v7532_x_2, &v7532_x_1);
        let v7534_x_2 = f_lean_int_emod(&v7533_x_2, &v7533_x_1);
        let v7535_x_1 = f_lean_int_add(&v7534_x_2, &v7534_x_1);
        let v7527_x_1 = c_l_std_time_instinhabitedplaindatetime_default_closed_1();
        let v7558_x_1 = c_l_std_time_instinhabitedplaindatetime_default_closed_5();
        let v7557_x_1 = c_l_std_time_instinhabitedplaindatetime_default_closed_5();
        let v7556_x_1 = c_l_std_time_instinhabitedplaindatetime_default_closed_5();
        let v7556_x_2 = c_l_std_time_instinhabitedplaindatetime_default_closed_6();
        let v7557_x_2 = f_lean_int_emod(&v7556_x_2, &v7556_x_1);
        let v7558_x_2 = f_lean_int_add(&v7557_x_2, &v7557_x_1);
        let v7527_x_2 = f_lean_int_emod(&v7558_x_2, &v7558_x_1);
        let v7535_x_2 = f_lean_int_add(&v7527_x_2, &v7527_x_1);
        let v7535_x_3 = c_l_std_time_instinhabitedplaindatetime_default_closed_0();
        let v7554_x_2 = ctor(0, [v7535_x_3.clone(), v7535_x_2.clone(), v7535_x_1.clone()], 0).finish();
        ctor(0, [v7554_x_2.clone(), v7554_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_instinhabitedplaindatetime_default_closed_0 "Std.Time.instInhabitedPlainDateTime.default._closed_0" = { let x_1 = nat(0); f_lean_nat_to_int(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_instinhabitedplaindatetime_default_closed_1 "Std.Time.instInhabitedPlainDateTime.default._closed_1" = { let x_1 = nat(1); f_lean_nat_to_int(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_instinhabitedplaindatetime_default_closed_14 "Std.Time.instInhabitedPlainDateTime.default._closed_14" = {
        let x_1 = c_l_std_time_instinhabitedplaindatetime_default_closed_1();
        let v7530_x_1 = c_l_std_time_instinhabitedplaindatetime_default_closed_1();
        let v7528_x_1 = nat(30);
        let v7529_x_1 = f_lean_nat_to_int(v7528_x_1.clone());
        let v7529_x_2 = c_l_std_time_instinhabitedplaindatetime_default_closed_1();
        let v7530_x_2 = f_lean_int_add(&v7529_x_2, &v7529_x_1);
        let x_2 = f_lean_int_sub(&v7530_x_2, &v7530_x_1);
        f_lean_int_add(&x_2, &x_1)
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_instinhabitedplaindatetime_default_closed_23 "Std.Time.instInhabitedPlainDateTime.default._closed_23" = {
        let x_1 = c_l_std_time_instinhabitedplaindatetime_default_closed_1();
        let v7539_x_1 = c_l_std_time_instinhabitedplaindatetime_default_closed_0();
        let v7537_x_1 = nat(23);
        let v7538_x_1 = f_lean_nat_to_int(v7537_x_1.clone());
        let v7538_x_2 = c_l_std_time_instinhabitedplaindatetime_default_closed_0();
        let v7539_x_2 = f_lean_int_add(&v7538_x_2, &v7538_x_1);
        let x_2 = f_lean_int_sub(&v7539_x_2, &v7539_x_1);
        f_lean_int_add(&x_2, &x_1)
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_instinhabitedplaindatetime_default_closed_24 "Std.Time.instInhabitedPlainDateTime.default._closed_24" = {
        let x_1 = c_l_std_time_instinhabitedplaindatetime_default_closed_0();
        f_lean_int_sub(&x_1, &x_1)
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_instinhabitedplaindatetime_default_closed_32 "Std.Time.instInhabitedPlainDateTime.default._closed_32" = {
        let x_1 = c_l_std_time_instinhabitedplaindatetime_default_closed_1();
        let v7547_x_1 = c_l_std_time_instinhabitedplaindatetime_default_closed_0();
        let v7544_x_1 = nat(59);
        let v7546_x_1 = f_lean_nat_to_int(v7544_x_1.clone());
        let v7546_x_2 = c_l_std_time_instinhabitedplaindatetime_default_closed_0();
        let v7547_x_2 = f_lean_int_add(&v7546_x_2, &v7546_x_1);
        let x_2 = f_lean_int_sub(&v7547_x_2, &v7547_x_1);
        f_lean_int_add(&x_2, &x_1)
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_instinhabitedplaindatetime_default_closed_5 "Std.Time.instInhabitedPlainDateTime.default._closed_5" = {
        let x_1 = c_l_std_time_instinhabitedplaindatetime_default_closed_1();
        let v7555_x_1 = c_l_std_time_instinhabitedplaindatetime_default_closed_1();
        let v7536_x_1 = nat(11);
        let v7545_x_1 = f_lean_nat_to_int(v7536_x_1.clone());
        let v7545_x_2 = c_l_std_time_instinhabitedplaindatetime_default_closed_1();
        let v7555_x_2 = f_lean_int_add(&v7545_x_2, &v7545_x_1);
        let x_2 = f_lean_int_sub(&v7555_x_2, &v7555_x_1);
        f_lean_int_add(&x_2, &x_1)
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_instinhabitedplaindatetime_default_closed_6 "Std.Time.instInhabitedPlainDateTime.default._closed_6" = {
        let x_1 = c_l_std_time_instinhabitedplaindatetime_default_closed_1();
        f_lean_int_sub(&x_1, &x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instInhabitedPlainTime", module = "Std.Time.Time.PlainTime")] pub c_l_std_time_instinhabitedplaintime "Std.Time.instInhabitedPlainTime" = {
        let v7568_x_1 = c_l_std_time_instreprplaintime_repr_redarg_closed_23();
        let v7568_x_2 = c_l_std_time_instinhabitedplaintime_closed_18();
        let v7567_x_1 = c_l_std_time_instreprplaintime_repr_redarg_closed_23();
        let v7566_x_1 = c_l_std_time_instinhabitedplaintime_closed_13();
        let v7565_x_1 = c_l_std_time_instinhabitedplaintime_closed_13();
        let v7564_x_1 = c_l_std_time_instinhabitedplaintime_closed_13();
        let v7564_x_2 = c_l_std_time_instinhabitedplaintime_closed_5();
        let v7565_x_2 = f_lean_int_emod(&v7564_x_2, &v7564_x_1);
        let v7566_x_2 = f_lean_int_add(&v7565_x_2, &v7565_x_1);
        let v7567_x_2 = f_lean_int_emod(&v7566_x_2, &v7566_x_1);
        let v7568_x_3 = f_lean_int_add(&v7567_x_2, &v7567_x_1);
        let v7573_x_1 = c_l_std_time_instreprplaintime_repr_redarg_closed_23();
        let v7572_x_1 = c_l_std_time_instinhabitedplaintime_closed_4();
        let v7571_x_1 = c_l_std_time_instinhabitedplaintime_closed_4();
        let v7570_x_1 = c_l_std_time_instinhabitedplaintime_closed_4();
        let v7570_x_2 = c_l_std_time_instinhabitedplaintime_closed_5();
        let v7571_x_2 = f_lean_int_emod(&v7570_x_2, &v7570_x_1);
        let v7572_x_2 = f_lean_int_add(&v7571_x_2, &v7571_x_1);
        let v7573_x_2 = f_lean_int_emod(&v7572_x_2, &v7572_x_1);
        let v7568_x_4 = f_lean_int_add(&v7573_x_2, &v7573_x_1);
        ctor(0, [v7568_x_4.clone(), v7568_x_3.clone(), v7568_x_2.clone(), v7568_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_instinhabitedplaintime_closed_13 "Std.Time.instInhabitedPlainTime._closed_13" = {
        let x_1 = c_l_std_time_instinhabitedplaintime_closed_3();
        let v7563_x_1 = c_l_std_time_instreprplaintime_repr_redarg_closed_23();
        let v7561_x_1 = nat(59);
        let v7562_x_1 = f_lean_nat_to_int(v7561_x_1.clone());
        let v7562_x_2 = c_l_std_time_instreprplaintime_repr_redarg_closed_23();
        let v7563_x_2 = f_lean_int_add(&v7562_x_2, &v7562_x_1);
        let x_2 = f_lean_int_sub(&v7563_x_2, &v7563_x_1);
        f_lean_int_add(&x_2, &x_1)
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_instinhabitedplaintime_closed_18 "Std.Time.instInhabitedPlainTime._closed_18" = {
        let x_1 = nat(0);
        let x_2 = 1u8;
        f_l_std_time_second_instofnatordinal(x_2, x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_instinhabitedplaintime_closed_3 "Std.Time.instInhabitedPlainTime._closed_3" = { let x_1 = nat(1); f_lean_nat_to_int(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_instinhabitedplaintime_closed_4 "Std.Time.instInhabitedPlainTime._closed_4" = {
        let x_1 = c_l_std_time_instinhabitedplaintime_closed_3();
        let v7569_x_1 = c_l_std_time_instreprplaintime_repr_redarg_closed_23();
        let v7559_x_1 = nat(23);
        let v7560_x_1 = f_lean_nat_to_int(v7559_x_1.clone());
        let v7560_x_2 = c_l_std_time_instreprplaintime_repr_redarg_closed_23();
        let v7569_x_2 = f_lean_int_add(&v7560_x_2, &v7560_x_1);
        let x_2 = f_lean_int_sub(&v7569_x_2, &v7569_x_1);
        f_lean_int_add(&x_2, &x_1)
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_instinhabitedplaintime_closed_5 "Std.Time.instInhabitedPlainTime._closed_5" = {
        let x_1 = c_l_std_time_instreprplaintime_repr_redarg_closed_23();
        f_lean_int_sub(&x_1, &x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instInhabitedTimestamp", module = "Std.Time.DateTime.Timestamp")] pub c_l_std_time_instinhabitedtimestamp "Std.Time.instInhabitedTimestamp" = { c_l_std_time_instinhabitedtimestamp_default() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instInhabitedTimestamp.default", module = "Std.Time.DateTime.Timestamp")] pub c_l_std_time_instinhabitedtimestamp_default "Std.Time.instInhabitedTimestamp.default" = {
        let v7624_x_1 = nat(0);
        let v7574_x_1 = f_lean_nat_to_int(v7624_x_1.clone());
        ctor(0, [v7574_x_1.clone(), v7574_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instInhabitedWallTime", module = "Std.Time.DateTime.WallTime")] pub c_l_std_time_instinhabitedwalltime "Std.Time.instInhabitedWallTime" = { c_l_std_time_instinhabitedwalltime_default() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instInhabitedWallTime.default", module = "Std.Time.DateTime.WallTime")] pub c_l_std_time_instinhabitedwalltime_default "Std.Time.instInhabitedWallTime.default" = {
        let v7626_x_1 = nat(0);
        let v7577_x_1 = f_lean_nat_to_int(v7626_x_1.clone());
        ctor(0, [v7577_x_1.clone(), v7577_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instLETimestamp", module = "Std.Time.DateTime.Timestamp")] pub c_l_std_time_instletimestamp "Std.Time.instLETimestamp" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instLEWallTime", module = "Std.Time.DateTime.WallTime")] pub c_l_std_time_instlewalltime "Std.Time.instLEWallTime" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instLTTimestamp", module = "Std.Time.DateTime.Timestamp")] pub c_l_std_time_instlttimestamp "Std.Time.instLTTimestamp" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instLTWallTime", module = "Std.Time.DateTime.WallTime")] pub c_l_std_time_instltwalltime "Std.Time.instLTWallTime" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instOrdDuration", module = "Std.Time.Duration")] pub c_l_std_time_instordduration "Std.Time.instOrdDuration" = {
        let v7583_x_1 = obj(p_l_std_time_instordduration_lam_1_boxed_0());
        let v7583_x_2 = obj(p_l_std_time_nanosecond_instordspan_aux_1_boxed_0());
        let v7584_x_1 = obj(p_l_compareon_boxed_4(boxed(0), boxed(0), v7583_x_2.clone(), v7583_x_1.clone()));
        let v7582_x_1 = obj(p_l_std_time_instordduration_lam_0_boxed_0());
        let v7582_x_2 = obj(p_l_std_time_second_instordoffset_aux_1_boxed_0());
        let v7584_x_2 = obj(p_l_compareon_boxed_4(boxed(0), boxed(0), v7582_x_2.clone(), v7582_x_1.clone()));
        obj(p_l_comparelex_boxed_4(boxed(0), boxed(0), v7584_x_2.clone(), v7584_x_1.clone()))
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instOrdPlainDate", module = "Std.Time.Date.PlainDate")] pub c_l_std_time_instordplaindate "Std.Time.instOrdPlainDate" = {
        let v7595_x_1 = obj(p_l_std_time_instordplaindate_lam_2_boxed_0());
        let v7595_x_2 = obj(p_l_std_time_day_instordordinal_aux_1_boxed_0());
        let v7596_x_1 = obj(p_l_compareon_boxed_4(boxed(0), boxed(0), v7595_x_2.clone(), v7595_x_1.clone()));
        let v7594_x_1 = obj(p_l_std_time_instordplaindate_lam_1_boxed_0());
        let v7594_x_2 = obj(p_l_std_time_month_instordordinal_aux_1_boxed_0());
        let v7596_x_2 = obj(p_l_compareon_boxed_4(boxed(0), boxed(0), v7594_x_2.clone(), v7594_x_1.clone()));
        let v7588_x_1 = obj(p_l_comparelex_boxed_4(boxed(0), boxed(0), v7596_x_2.clone(), v7596_x_1.clone()));
        let v7593_x_1 = obj(p_l_std_time_instordplaindate_lam_0_boxed_0());
        let v7593_x_2 = obj(p_l_std_time_year_instordoffset_aux_1_boxed_0());
        let v7588_x_2 = obj(p_l_compareon_boxed_4(boxed(0), boxed(0), v7593_x_2.clone(), v7593_x_1.clone()));
        obj(p_l_comparelex_boxed_4(boxed(0), boxed(0), v7588_x_2.clone(), v7588_x_1.clone()))
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instOrdPlainDateTime", module = "Std.Time.DateTime.PlainDateTime")] pub c_l_std_time_instordplaindatetime "Std.Time.instOrdPlainDateTime" = {
        let v7600_x_1 = obj(p_l_std_time_instordplaindatetime_lam_1_boxed_0());
        let v7600_x_2 = G_L_STD_TIME_INSTORDPLAINTIME.get().clone();
        let v7601_x_1 = obj(p_l_compareon_boxed_4(boxed(0), boxed(0), v7600_x_2.clone(), v7600_x_1.clone()));
        let v7599_x_1 = obj(p_l_std_time_instordplaindatetime_lam_0_boxed_0());
        let v7599_x_2 = G_L_STD_TIME_INSTORDPLAINDATE.get().clone();
        let v7601_x_2 = obj(p_l_compareon_boxed_4(boxed(0), boxed(0), v7599_x_2.clone(), v7599_x_1.clone()));
        obj(p_l_comparelex_boxed_4(boxed(0), boxed(0), v7601_x_2.clone(), v7601_x_1.clone()))
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instOrdPlainTime", module = "Std.Time.Time.PlainTime")] pub c_l_std_time_instordplaintime "Std.Time.instOrdPlainTime" = {
        let v7605_x_1 = obj(p_l_std_time_instordplaintime_lam_3_boxed_0());
        let v7605_x_2 = obj(p_l_std_time_nanosecond_instordordinal_aux_1_boxed_0());
        let v7606_x_1 = obj(p_l_compareon_boxed_4(boxed(0), boxed(0), v7605_x_2.clone(), v7605_x_1.clone()));
        let v7604_x_1 = obj(p_l_std_time_instordplaintime_lam_2_boxed_0());
        let v7616_x_1 = 1u8;
        let v7616_x_2 = boxed(v7616_x_1 as usize);
        let v7604_x_2 = obj(p_l_std_time_second_instordordinal_aux_1_boxed_1(v7616_x_2.clone()));
        let v7606_x_2 = obj(p_l_compareon_boxed_4(boxed(0), boxed(0), v7604_x_2.clone(), v7604_x_1.clone()));
        let v7607_x_1 = obj(p_l_comparelex_boxed_4(boxed(0), boxed(0), v7606_x_2.clone(), v7606_x_1.clone()));
        let v7615_x_1 = obj(p_l_std_time_instordplaintime_lam_1_boxed_0());
        let v7615_x_2 = obj(p_l_std_time_minute_instordordinal_aux_1_boxed_0());
        let v7607_x_2 = obj(p_l_compareon_boxed_4(boxed(0), boxed(0), v7615_x_2.clone(), v7615_x_1.clone()));
        let v7608_x_1 = obj(p_l_comparelex_boxed_4(boxed(0), boxed(0), v7607_x_2.clone(), v7607_x_1.clone()));
        let v7614_x_1 = obj(p_l_std_time_instordplaintime_lam_0_boxed_0());
        let v7614_x_2 = obj(p_l_std_time_hour_instordordinal_aux_1_boxed_0());
        let v7608_x_2 = obj(p_l_compareon_boxed_4(boxed(0), boxed(0), v7614_x_2.clone(), v7614_x_1.clone()));
        obj(p_l_comparelex_boxed_4(boxed(0), boxed(0), v7608_x_2.clone(), v7608_x_1.clone()))
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instOrdTimestamp", module = "Std.Time.DateTime.Timestamp")] pub c_l_std_time_instordtimestamp "Std.Time.instOrdTimestamp" = {
        let v7618_x_1 = obj(p_l_std_time_instordtimestamp_lam_0_boxed_0());
        let v7618_x_2 = G_L_STD_TIME_INSTORDDURATION.get().clone();
        obj(p_l_compareon_boxed_4(boxed(0), boxed(0), v7618_x_2.clone(), v7618_x_1.clone()))
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instOrdWallTime", module = "Std.Time.DateTime.WallTime")] pub c_l_std_time_instordwalltime "Std.Time.instOrdWallTime" = {
        let v7620_x_1 = obj(p_l_std_time_instordwalltime_lam_0_boxed_0());
        let v7620_x_2 = G_L_STD_TIME_INSTORDDURATION.get().clone();
        obj(p_l_compareon_boxed_4(boxed(0), boxed(0), v7620_x_2.clone(), v7620_x_1.clone()))
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instReprDuration_1", module = "Std.Time.Duration")] pub c_l_std_time_instreprduration_1 "Std.Time.instReprDuration_1" = { obj(p_l_std_time_instreprduration_1_lam_0_boxed_0()) } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_instreprplaintime_repr_redarg_closed_23 "Std.Time.instReprPlainTime.repr._redArg._closed_23" = { let x_1 = nat(0); f_lean_nat_to_int(x_1.clone()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instReprTimestamp_1", module = "Std.Time.DateTime.Timestamp")] pub c_l_std_time_instreprtimestamp_1 "Std.Time.instReprTimestamp_1" = { obj(p_l_std_time_instreprtimestamp_1_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instReprWallTime_1", module = "Std.Time.DateTime.WallTime")] pub c_l_std_time_instreprwalltime_1 "Std.Time.instReprWallTime_1" = { obj(p_l_std_time_instreprwalltime_1_lam_0_boxed_0()) } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_instreprweekday_repr_closed_15 "Std.Time.instReprWeekday.repr._closed_15" = { let x_1 = nat(1); f_lean_nat_to_int(x_1.clone()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instToStringDuration", module = "Std.Time.Duration")] pub c_l_std_time_insttostringduration "Std.Time.instToStringDuration" = { obj(p_l_std_time_insttostringduration_lam_0_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instToStringTimestamp", module = "Std.Time.DateTime.Timestamp")] pub c_l_std_time_insttostringtimestamp "Std.Time.instToStringTimestamp" = { obj(p_l_std_time_insttostringtimestamp_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instToStringWallTime", module = "Std.Time.DateTime.WallTime")] pub c_l_std_time_insttostringwalltime "Std.Time.instToStringWallTime" = { obj(p_l_std_time_insttostringwalltime_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.PlainDate.instHAddOffset", module = "Std.Time.Date.PlainDate")] pub c_l_std_time_plaindate_insthaddoffset "Std.Time.PlainDate.instHAddOffset" = { obj(p_l_std_time_plaindate_adddays_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.PlainDate.instHAddOffset_1", module = "Std.Time.Date.PlainDate")] pub c_l_std_time_plaindate_insthaddoffset_1 "Std.Time.PlainDate.instHAddOffset_1" = { obj(p_l_std_time_plaindate_addweeks_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.PlainDate.instHSubDuration", module = "Std.Time.DateTime.PlainDateTime")] pub c_l_std_time_plaindate_insthsubduration "Std.Time.PlainDate.instHSubDuration" = { obj(p_l_std_time_plaindate_insthsubduration_lam_0_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.PlainDate.instHSubOffset", module = "Std.Time.Date.PlainDate")] pub c_l_std_time_plaindate_insthsuboffset "Std.Time.PlainDate.instHSubOffset" = { obj(p_l_std_time_plaindate_subdays_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.PlainDate.instHSubOffset_1", module = "Std.Time.Date.PlainDate")] pub c_l_std_time_plaindate_insthsuboffset_1 "Std.Time.PlainDate.instHSubOffset_1" = { obj(p_l_std_time_plaindate_subweeks_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.PlainDate.instInhabited", module = "Std.Time.Date.PlainDate")] pub c_l_std_time_plaindate_instinhabited "Std.Time.PlainDate.instInhabited" = {
        let v7779_x_1 = c_l_std_time_instinhabitedplaindate_closed_17();
        let v7779_x_2 = c_l_std_time_instinhabitedplaindate_closed_9();
        let v7622_x_1 = nat(0);
        let v7779_x_3 = f_lean_nat_to_int(v7622_x_1.clone());
        ctor(0, [v7779_x_3.clone(), v7779_x_2.clone(), v7779_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.PlainDateTime.instHAddDuration", module = "Std.Time.DateTime.PlainDateTime")] pub c_l_std_time_plaindatetime_insthaddduration "Std.Time.PlainDateTime.instHAddDuration" = { obj(p_l_std_time_plaindatetime_insthaddduration_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.PlainDateTime.instHAddOffset", module = "Std.Time.DateTime.PlainDateTime")] pub c_l_std_time_plaindatetime_insthaddoffset "Std.Time.PlainDateTime.instHAddOffset" = { obj(p_l_std_time_plaindatetime_adddays_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.PlainDateTime.instHAddOffset_1", module = "Std.Time.DateTime.PlainDateTime")] pub c_l_std_time_plaindatetime_insthaddoffset_1 "Std.Time.PlainDateTime.instHAddOffset_1" = { obj(p_l_std_time_plaindatetime_addweeks_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.PlainDateTime.instHAddOffset_2", module = "Std.Time.DateTime.PlainDateTime")] pub c_l_std_time_plaindatetime_insthaddoffset_2 "Std.Time.PlainDateTime.instHAddOffset_2" = { obj(p_l_std_time_plaindatetime_addhours_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.PlainDateTime.instHAddOffset_3", module = "Std.Time.DateTime.PlainDateTime")] pub c_l_std_time_plaindatetime_insthaddoffset_3 "Std.Time.PlainDateTime.instHAddOffset_3" = { obj(p_l_std_time_plaindatetime_addminutes_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.PlainDateTime.instHAddOffset_4", module = "Std.Time.DateTime.PlainDateTime")] pub c_l_std_time_plaindatetime_insthaddoffset_4 "Std.Time.PlainDateTime.instHAddOffset_4" = { obj(p_l_std_time_plaindatetime_addmilliseconds_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.PlainDateTime.instHAddOffset_5", module = "Std.Time.DateTime.PlainDateTime")] pub c_l_std_time_plaindatetime_insthaddoffset_5 "Std.Time.PlainDateTime.instHAddOffset_5" = { obj(p_l_std_time_plaindatetime_addseconds_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.PlainDateTime.instHAddOffset_6", module = "Std.Time.DateTime.PlainDateTime")] pub c_l_std_time_plaindatetime_insthaddoffset_6 "Std.Time.PlainDateTime.instHAddOffset_6" = { obj(p_l_std_time_plaindatetime_addnanoseconds_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.PlainDateTime.instHSubDuration", module = "Std.Time.DateTime.PlainDateTime")] pub c_l_std_time_plaindatetime_insthsubduration "Std.Time.PlainDateTime.instHSubDuration" = { obj(p_l_std_time_plaindatetime_insthsubduration_lam_0_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.PlainDateTime.instHSubOffset", module = "Std.Time.DateTime.PlainDateTime")] pub c_l_std_time_plaindatetime_insthsuboffset "Std.Time.PlainDateTime.instHSubOffset" = { obj(p_l_std_time_plaindatetime_subdays_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.PlainDateTime.instHSubOffset_1", module = "Std.Time.DateTime.PlainDateTime")] pub c_l_std_time_plaindatetime_insthsuboffset_1 "Std.Time.PlainDateTime.instHSubOffset_1" = { obj(p_l_std_time_plaindatetime_subweeks_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.PlainDateTime.instHSubOffset_2", module = "Std.Time.DateTime.PlainDateTime")] pub c_l_std_time_plaindatetime_insthsuboffset_2 "Std.Time.PlainDateTime.instHSubOffset_2" = { obj(p_l_std_time_plaindatetime_subhours_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.PlainDateTime.instHSubOffset_3", module = "Std.Time.DateTime.PlainDateTime")] pub c_l_std_time_plaindatetime_insthsuboffset_3 "Std.Time.PlainDateTime.instHSubOffset_3" = { obj(p_l_std_time_plaindatetime_subminutes_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.PlainDateTime.instHSubOffset_4", module = "Std.Time.DateTime.PlainDateTime")] pub c_l_std_time_plaindatetime_insthsuboffset_4 "Std.Time.PlainDateTime.instHSubOffset_4" = { obj(p_l_std_time_plaindatetime_submilliseconds_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.PlainDateTime.instHSubOffset_5", module = "Std.Time.DateTime.PlainDateTime")] pub c_l_std_time_plaindatetime_insthsuboffset_5 "Std.Time.PlainDateTime.instHSubOffset_5" = { obj(p_l_std_time_plaindatetime_subseconds_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.PlainDateTime.instHSubOffset_6", module = "Std.Time.DateTime.PlainDateTime")] pub c_l_std_time_plaindatetime_insthsuboffset_6 "Std.Time.PlainDateTime.instHSubOffset_6" = { obj(p_l_std_time_plaindatetime_subnanoseconds_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.PlainTime.instHAddOffset", module = "Std.Time.Time.PlainTime")] pub c_l_std_time_plaintime_insthaddoffset "Std.Time.PlainTime.instHAddOffset" = { obj(p_l_std_time_plaintime_addnanoseconds_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.PlainTime.instHAddOffset_1", module = "Std.Time.Time.PlainTime")] pub c_l_std_time_plaintime_insthaddoffset_1 "Std.Time.PlainTime.instHAddOffset_1" = { obj(p_l_std_time_plaintime_addmilliseconds_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.PlainTime.instHAddOffset_2", module = "Std.Time.Time.PlainTime")] pub c_l_std_time_plaintime_insthaddoffset_2 "Std.Time.PlainTime.instHAddOffset_2" = { obj(p_l_std_time_plaintime_addseconds_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.PlainTime.instHAddOffset_3", module = "Std.Time.Time.PlainTime")] pub c_l_std_time_plaintime_insthaddoffset_3 "Std.Time.PlainTime.instHAddOffset_3" = { obj(p_l_std_time_plaintime_addminutes_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.PlainTime.instHAddOffset_4", module = "Std.Time.Time.PlainTime")] pub c_l_std_time_plaintime_insthaddoffset_4 "Std.Time.PlainTime.instHAddOffset_4" = { obj(p_l_std_time_plaintime_addhours_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.PlainTime.instHSubOffset", module = "Std.Time.Time.PlainTime")] pub c_l_std_time_plaintime_insthsuboffset "Std.Time.PlainTime.instHSubOffset" = { obj(p_l_std_time_plaintime_subnanoseconds_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.PlainTime.instHSubOffset_1", module = "Std.Time.Time.PlainTime")] pub c_l_std_time_plaintime_insthsuboffset_1 "Std.Time.PlainTime.instHSubOffset_1" = { obj(p_l_std_time_plaintime_submilliseconds_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.PlainTime.instHSubOffset_2", module = "Std.Time.Time.PlainTime")] pub c_l_std_time_plaintime_insthsuboffset_2 "Std.Time.PlainTime.instHSubOffset_2" = { obj(p_l_std_time_plaintime_subseconds_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.PlainTime.instHSubOffset_3", module = "Std.Time.Time.PlainTime")] pub c_l_std_time_plaintime_insthsuboffset_3 "Std.Time.PlainTime.instHSubOffset_3" = { obj(p_l_std_time_plaintime_subminutes_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.PlainTime.instHSubOffset_4", module = "Std.Time.Time.PlainTime")] pub c_l_std_time_plaintime_insthsuboffset_4 "Std.Time.PlainTime.instHSubOffset_4" = { obj(p_l_std_time_plaintime_subhours_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.PlainTime.midnight", module = "Std.Time.Time.PlainTime")] pub c_l_std_time_plaintime_midnight "Std.Time.PlainTime.midnight" = {
        let v7819_x_1 = c_l_std_time_instreprplaintime_repr_redarg_closed_23();
        let v7819_x_2 = c_l_std_time_instinhabitedplaintime_closed_18();
        let v7818_x_1 = c_l_std_time_instreprplaintime_repr_redarg_closed_23();
        let v7817_x_1 = c_l_std_time_plaintime_midnight_closed_11();
        let v7816_x_1 = c_l_std_time_plaintime_midnight_closed_11();
        let v7815_x_1 = c_l_std_time_plaintime_midnight_closed_11();
        let v7815_x_2 = c_l_std_time_instinhabitedplaintime_closed_5();
        let v7816_x_2 = f_lean_int_emod(&v7815_x_2, &v7815_x_1);
        let v7817_x_2 = f_lean_int_add(&v7816_x_2, &v7816_x_1);
        let v7818_x_2 = f_lean_int_emod(&v7817_x_2, &v7817_x_1);
        let v7819_x_3 = f_lean_int_add(&v7818_x_2, &v7818_x_1);
        let v7824_x_1 = c_l_std_time_instreprplaintime_repr_redarg_closed_23();
        let v7823_x_1 = c_l_std_time_plaintime_midnight_closed_3();
        let v7822_x_1 = c_l_std_time_plaintime_midnight_closed_3();
        let v7821_x_1 = c_l_std_time_plaintime_midnight_closed_3();
        let v7821_x_2 = c_l_std_time_instinhabitedplaintime_closed_5();
        let v7822_x_2 = f_lean_int_emod(&v7821_x_2, &v7821_x_1);
        let v7823_x_2 = f_lean_int_add(&v7822_x_2, &v7822_x_1);
        let v7824_x_2 = f_lean_int_emod(&v7823_x_2, &v7823_x_1);
        let v7819_x_4 = f_lean_int_add(&v7824_x_2, &v7824_x_1);
        ctor(0, [v7819_x_4.clone(), v7819_x_3.clone(), v7819_x_2.clone(), v7819_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_plaintime_midnight_closed_11 "Std.Time.PlainTime.midnight._closed_11" = {
        let x_1 = c_l_std_time_instinhabitedplaintime_closed_3();
        let v7814_x_1 = c_l_std_time_instreprplaintime_repr_redarg_closed_23();
        let v7825_x_1 = nat(59);
        let v7826_x_1 = f_lean_nat_to_int(v7825_x_1.clone());
        let v7826_x_2 = c_l_std_time_instreprplaintime_repr_redarg_closed_23();
        let v7814_x_2 = f_lean_int_add(&v7826_x_2, &v7826_x_1);
        let x_2 = f_lean_int_sub(&v7814_x_2, &v7814_x_1);
        f_lean_int_add(&x_2, &x_1)
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_plaintime_midnight_closed_3 "Std.Time.PlainTime.midnight._closed_3" = {
        let x_1 = c_l_std_time_instinhabitedplaintime_closed_3();
        let v7820_x_1 = c_l_std_time_instreprplaintime_repr_redarg_closed_23();
        let v7812_x_1 = nat(23);
        let v7813_x_1 = f_lean_nat_to_int(v7812_x_1.clone());
        let v7813_x_2 = c_l_std_time_instreprplaintime_repr_redarg_closed_23();
        let v7820_x_2 = f_lean_int_add(&v7813_x_2, &v7813_x_1);
        let x_2 = f_lean_int_sub(&v7820_x_2, &v7820_x_1);
        f_lean_int_add(&x_2, &x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Timestamp.instHAddDuration", module = "Std.Time.DateTime.Timestamp")] pub c_l_std_time_timestamp_insthaddduration "Std.Time.Timestamp.instHAddDuration" = { obj(p_l_std_time_timestamp_addduration_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Timestamp.instHAddOffset", module = "Std.Time.DateTime.Timestamp")] pub c_l_std_time_timestamp_insthaddoffset "Std.Time.Timestamp.instHAddOffset" = { obj(p_l_std_time_timestamp_adddays_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Timestamp.instHAddOffset_1", module = "Std.Time.DateTime.Timestamp")] pub c_l_std_time_timestamp_insthaddoffset_1 "Std.Time.Timestamp.instHAddOffset_1" = { obj(p_l_std_time_timestamp_addweeks_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Timestamp.instHAddOffset_2", module = "Std.Time.DateTime.Timestamp")] pub c_l_std_time_timestamp_insthaddoffset_2 "Std.Time.Timestamp.instHAddOffset_2" = { obj(p_l_std_time_timestamp_addhours_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Timestamp.instHAddOffset_3", module = "Std.Time.DateTime.Timestamp")] pub c_l_std_time_timestamp_insthaddoffset_3 "Std.Time.Timestamp.instHAddOffset_3" = { obj(p_l_std_time_timestamp_addminutes_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Timestamp.instHAddOffset_4", module = "Std.Time.DateTime.Timestamp")] pub c_l_std_time_timestamp_insthaddoffset_4 "Std.Time.Timestamp.instHAddOffset_4" = { obj(p_l_std_time_timestamp_addseconds_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Timestamp.instHAddOffset_5", module = "Std.Time.DateTime.Timestamp")] pub c_l_std_time_timestamp_insthaddoffset_5 "Std.Time.Timestamp.instHAddOffset_5" = { obj(p_l_std_time_timestamp_addmilliseconds_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Timestamp.instHAddOffset_6", module = "Std.Time.DateTime.Timestamp")] pub c_l_std_time_timestamp_insthaddoffset_6 "Std.Time.Timestamp.instHAddOffset_6" = { obj(p_l_std_time_timestamp_addnanoseconds_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Timestamp.instHSubDuration", module = "Std.Time.DateTime.Timestamp")] pub c_l_std_time_timestamp_insthsubduration "Std.Time.Timestamp.instHSubDuration" = { obj(p_l_std_time_timestamp_subduration_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Timestamp.instHSubDuration_1", module = "Std.Time.DateTime.Timestamp")] pub c_l_std_time_timestamp_insthsubduration_1 "Std.Time.Timestamp.instHSubDuration_1" = { obj(p_l_std_time_timestamp_insthsubduration_1_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Timestamp.instHSubOffset", module = "Std.Time.DateTime.Timestamp")] pub c_l_std_time_timestamp_insthsuboffset "Std.Time.Timestamp.instHSubOffset" = { obj(p_l_std_time_timestamp_subdays_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Timestamp.instHSubOffset_1", module = "Std.Time.DateTime.Timestamp")] pub c_l_std_time_timestamp_insthsuboffset_1 "Std.Time.Timestamp.instHSubOffset_1" = { obj(p_l_std_time_timestamp_subweeks_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Timestamp.instHSubOffset_2", module = "Std.Time.DateTime.Timestamp")] pub c_l_std_time_timestamp_insthsuboffset_2 "Std.Time.Timestamp.instHSubOffset_2" = { obj(p_l_std_time_timestamp_subhours_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Timestamp.instHSubOffset_3", module = "Std.Time.DateTime.Timestamp")] pub c_l_std_time_timestamp_insthsuboffset_3 "Std.Time.Timestamp.instHSubOffset_3" = { obj(p_l_std_time_timestamp_subminutes_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Timestamp.instHSubOffset_4", module = "Std.Time.DateTime.Timestamp")] pub c_l_std_time_timestamp_insthsuboffset_4 "Std.Time.Timestamp.instHSubOffset_4" = { obj(p_l_std_time_timestamp_subseconds_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Timestamp.instHSubOffset_5", module = "Std.Time.DateTime.Timestamp")] pub c_l_std_time_timestamp_insthsuboffset_5 "Std.Time.Timestamp.instHSubOffset_5" = { obj(p_l_std_time_timestamp_submilliseconds_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Timestamp.instHSubOffset_6", module = "Std.Time.DateTime.Timestamp")] pub c_l_std_time_timestamp_insthsuboffset_6 "Std.Time.Timestamp.instHSubOffset_6" = { obj(p_l_std_time_timestamp_subnanoseconds_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.WallTime.instHAddDuration", module = "Std.Time.DateTime.WallTime")] pub c_l_std_time_walltime_insthaddduration "Std.Time.WallTime.instHAddDuration" = { obj(p_l_std_time_walltime_addduration_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.WallTime.instHAddOffset", module = "Std.Time.DateTime.WallTime")] pub c_l_std_time_walltime_insthaddoffset "Std.Time.WallTime.instHAddOffset" = { obj(p_l_std_time_walltime_adddays_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.WallTime.instHAddOffset_1", module = "Std.Time.DateTime.WallTime")] pub c_l_std_time_walltime_insthaddoffset_1 "Std.Time.WallTime.instHAddOffset_1" = { obj(p_l_std_time_walltime_addweeks_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.WallTime.instHAddOffset_2", module = "Std.Time.DateTime.WallTime")] pub c_l_std_time_walltime_insthaddoffset_2 "Std.Time.WallTime.instHAddOffset_2" = { obj(p_l_std_time_walltime_addhours_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.WallTime.instHAddOffset_3", module = "Std.Time.DateTime.WallTime")] pub c_l_std_time_walltime_insthaddoffset_3 "Std.Time.WallTime.instHAddOffset_3" = { obj(p_l_std_time_walltime_addminutes_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.WallTime.instHAddOffset_4", module = "Std.Time.DateTime.WallTime")] pub c_l_std_time_walltime_insthaddoffset_4 "Std.Time.WallTime.instHAddOffset_4" = { obj(p_l_std_time_walltime_addseconds_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.WallTime.instHAddOffset_5", module = "Std.Time.DateTime.WallTime")] pub c_l_std_time_walltime_insthaddoffset_5 "Std.Time.WallTime.instHAddOffset_5" = { obj(p_l_std_time_walltime_addmilliseconds_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.WallTime.instHAddOffset_6", module = "Std.Time.DateTime.WallTime")] pub c_l_std_time_walltime_insthaddoffset_6 "Std.Time.WallTime.instHAddOffset_6" = { obj(p_l_std_time_walltime_addnanoseconds_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.WallTime.instHSubDuration", module = "Std.Time.DateTime.WallTime")] pub c_l_std_time_walltime_insthsubduration "Std.Time.WallTime.instHSubDuration" = { obj(p_l_std_time_walltime_subduration_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.WallTime.instHSubDuration_1", module = "Std.Time.DateTime.WallTime")] pub c_l_std_time_walltime_insthsubduration_1 "Std.Time.WallTime.instHSubDuration_1" = { obj(p_l_std_time_walltime_insthsubduration_1_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.WallTime.instHSubOffset", module = "Std.Time.DateTime.WallTime")] pub c_l_std_time_walltime_insthsuboffset "Std.Time.WallTime.instHSubOffset" = { obj(p_l_std_time_walltime_subdays_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.WallTime.instHSubOffset_1", module = "Std.Time.DateTime.WallTime")] pub c_l_std_time_walltime_insthsuboffset_1 "Std.Time.WallTime.instHSubOffset_1" = { obj(p_l_std_time_walltime_subweeks_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.WallTime.instHSubOffset_2", module = "Std.Time.DateTime.WallTime")] pub c_l_std_time_walltime_insthsuboffset_2 "Std.Time.WallTime.instHSubOffset_2" = { obj(p_l_std_time_walltime_subhours_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.WallTime.instHSubOffset_3", module = "Std.Time.DateTime.WallTime")] pub c_l_std_time_walltime_insthsuboffset_3 "Std.Time.WallTime.instHSubOffset_3" = { obj(p_l_std_time_walltime_subminutes_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.WallTime.instHSubOffset_4", module = "Std.Time.DateTime.WallTime")] pub c_l_std_time_walltime_insthsuboffset_4 "Std.Time.WallTime.instHSubOffset_4" = { obj(p_l_std_time_walltime_subseconds_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.WallTime.instHSubOffset_5", module = "Std.Time.DateTime.WallTime")] pub c_l_std_time_walltime_insthsuboffset_5 "Std.Time.WallTime.instHSubOffset_5" = { obj(p_l_std_time_walltime_submilliseconds_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.WallTime.instHSubOffset_6", module = "Std.Time.DateTime.WallTime")] pub c_l_std_time_walltime_insthsuboffset_6 "Std.Time.WallTime.instHSubOffset_6" = { obj(p_l_std_time_walltime_subnanoseconds_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Weekday.instInhabitedOrdinal", module = "Std.Time.Date.Unit.Weekday")] pub c_l_std_time_weekday_instinhabitedordinal "Std.Time.Weekday.instInhabitedOrdinal" = {
        let v7941_x_1 = c_l_std_time_instreprweekday_repr_closed_15();
        let v7940_x_1 = c_l_std_time_weekday_instofnatordinal_aux_1_closed_3();
        let v7939_x_1 = c_l_std_time_weekday_instofnatordinal_aux_1_closed_3();
        let v7938_x_1 = c_l_std_time_weekday_instofnatordinal_aux_1_closed_3();
        let v7937_x_1 = c_l_std_time_instreprweekday_repr_closed_15();
        let v7938_x_2 = f_lean_int_sub(&v7937_x_1, &v7937_x_1);
        let v7939_x_2 = f_lean_int_emod(&v7938_x_2, &v7938_x_1);
        let v7940_x_2 = f_lean_int_add(&v7939_x_2, &v7939_x_1);
        let v7941_x_2 = f_lean_int_emod(&v7940_x_2, &v7940_x_1);
        f_lean_int_add(&v7941_x_2, &v7941_x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Weekday.instLEOrdinal", module = "Std.Time.Date.Unit.Weekday")] pub c_l_std_time_weekday_instleordinal "Std.Time.Weekday.instLEOrdinal" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Weekday.instLTOrdinal", module = "Std.Time.Date.Unit.Weekday")] pub c_l_std_time_weekday_instltordinal "Std.Time.Weekday.instLTOrdinal" = { boxed(0) } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_weekday_instofnatordinal_aux_1_closed_3 "Std.Time.Weekday.instOfNatOrdinal._aux_1._closed_3" = {
        let x_1 = c_l_std_time_instreprweekday_repr_closed_15();
        let v7944_x_1 = c_l_std_time_instreprweekday_repr_closed_15();
        let v7942_x_1 = nat(6);
        let v7943_x_1 = f_lean_nat_to_int(v7942_x_1.clone());
        let v7943_x_2 = c_l_std_time_instreprweekday_repr_closed_15();
        let v7944_x_2 = f_lean_int_add(&v7943_x_2, &v7943_x_1);
        let x_2 = f_lean_int_sub(&v7944_x_2, &v7944_x_1);
        f_lean_int_add(&x_2, &x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Weekday.instOrd", module = "Std.Time.Date.Unit.Weekday")] pub c_l_std_time_weekday_instord "Std.Time.Weekday.instOrd" = {
        let v7946_x_1 = obj(p_l_std_time_weekday_toordinal_boxed_0());
        let v7946_x_2 = c_l_std_time_weekday_instordordinal_closed_0();
        obj(p_l_compareon_boxed_4(boxed(0), boxed(0), v7946_x_2.clone(), v7946_x_1.clone()))
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Weekday.instOrdOrdinal", module = "Std.Time.Date.Unit.Weekday")] pub c_l_std_time_weekday_instordordinal "Std.Time.Weekday.instOrdOrdinal" = { c_l_std_time_weekday_instordordinal_closed_0() } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_weekday_instordordinal_closed_0 "Std.Time.Weekday.instOrdOrdinal._closed_0" = { obj(p_l_std_time_weekday_instordordinal_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Weekday.instReprOrdinal", module = "Std.Time.Date.Unit.Weekday")] pub c_l_std_time_weekday_instreprordinal "Std.Time.Weekday.instReprOrdinal" = { obj(p_l_std_time_weekday_instreprordinal_lam_0_boxed_0()) } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "calendar/derived.rs"]
pub mod derived;
