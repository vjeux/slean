//! The functions Lean's compiler makes of Std.Time's instances (src/Std/Time/Date/Basic.lean,
//! Date/PlainDate.lean, Date/Unit/Year.lean, Time/PlainTime.lean, Time/HourMarker.lean,
//! Time/Unit/Nanosecond.lean, Duration.lean, DateTime/Timestamp.lean, DateTime/WallTime.lean,
//! DateTime/PlainDateTime.lean, Zoned/TimeZone.lean, Zoned/DateTime.lean, Format/Basic.lean,
//! Format.lean; Copyright (c) 2024 Lean FRO, LLC, Apache 2.0), ported from those sources (spec 002
//! FR7): the operators' and projections' lambdas the instances close over.
//!
//! At run time an offset (`UnitVal`), an ordinal (`Bounded`) and a year are their `Int`; a
//! `Duration` is its seconds and nanoseconds; a `Timestamp` and a `WallTime` are their `Duration`
//! (structures of one field); a `PlainDate` is its year, month and day, a `PlainTime` its hour,
//! minute, second and nanosecond, a `PlainDateTime` its date and time, a `DateTime` its timestamp
//! and its date's thunk.

use crate::core_data::init::data::format::basic::paren;
use lean_obj::{Int, LString, Nat, Obj, Value as _};
use lean_types::init::data::format::basic::{Format, FormatApi as _};

/// Nanoseconds in one unit of each offset, finest first: Nanosecond, Millisecond, Second, Minute,
/// Hour, Day, Week.
const UNITS: [i64; 7] = [
    1,
    1_000_000,
    1_000_000_000,
    60_000_000_000,
    3_600_000_000_000,
    86_400_000_000_000,
    604_800_000_000_000,
];

const BILLION: i64 = 1_000_000_000;

/// Date/Basic.lean's `k`-th `HAdd` (or `HSub`) instance between offsets of two different units
/// (declared by the left unit, finest first, then by the right one over the other six, finest
/// first): both sides in the finer unit (`toNanoseconds`, `toMilliseconds`, ... multiply by the
/// ratio), added (subtracted).
fn offset_op(k: usize, sub: bool, x: &Obj, y: &Obj) -> Obj {
    let xi = k / 6;
    let j = k % 6;
    let yi = if j < xi { j } else { j + 1 };
    let r = xi.min(yi);
    let a = Int::cast_ref(x).mul(&Int::from_i64(UNITS[xi] / UNITS[r]));
    let b = Int::cast_ref(y).mul(&Int::from_i64(UNITS[yi] / UNITS[r]));
    if sub { a.sub(&b) } else { a.add(&b) }.into_obj()
}

macro_rules! offset_ops {
    ($($k:literal: $(#[$add_lean:meta])* $add:ident, $(#[$sub_lean:meta])* $sub:ident;)*) => {
        $(
            /// `instHAddOffsetOffset[_k]`'s `hAdd x y` (Date/Basic.lean), see [`offset_op`].
            $(#[$add_lean])* pub fn $add(x: &Obj, y: &Obj) -> Obj {
                offset_op($k, false, x, y)
            }
            /// `instHSubOffsetOffset[_k]`'s `hSub x y` (Date/Basic.lean), see [`offset_op`].
            $(#[$sub_lean])* pub fn $sub(x: &Obj, y: &Obj) -> Obj {
                offset_op($k, true, x, y)
            }
        )*
    };
}

offset_ops! {
    0: #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset._lam_0", boxed)] inst_hadd_offset_offset_lam_0, #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset._lam_0", boxed)] inst_hsub_offset_offset_lam_0;
    1: #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_1._lam_0", boxed)] inst_hadd_offset_offset_1_lam_0, #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_1._lam_0", boxed)] inst_hsub_offset_offset_1_lam_0;
    2: #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_2._lam_0", boxed)] inst_hadd_offset_offset_2_lam_0, #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_2._lam_0", boxed)] inst_hsub_offset_offset_2_lam_0;
    3: #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_3._lam_0", boxed)] inst_hadd_offset_offset_3_lam_0, #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_3._lam_0", boxed)] inst_hsub_offset_offset_3_lam_0;
    4: #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_4._lam_0", boxed)] inst_hadd_offset_offset_4_lam_0, #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_4._lam_0", boxed)] inst_hsub_offset_offset_4_lam_0;
    5: #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_5._lam_0", boxed)] inst_hadd_offset_offset_5_lam_0, #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_5._lam_0", boxed)] inst_hsub_offset_offset_5_lam_0;
    6: #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_6._lam_0", boxed)] inst_hadd_offset_offset_6_lam_0, #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_6._lam_0", boxed)] inst_hsub_offset_offset_6_lam_0;
    7: #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_7._lam_0", boxed)] inst_hadd_offset_offset_7_lam_0, #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_7._lam_0", boxed)] inst_hsub_offset_offset_7_lam_0;
    8: #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_8._lam_0", boxed)] inst_hadd_offset_offset_8_lam_0, #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_8._lam_0", boxed)] inst_hsub_offset_offset_8_lam_0;
    9: #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_9._lam_0", boxed)] inst_hadd_offset_offset_9_lam_0, inst_hsub_offset_offset_9_lam_0;
    10: #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_10._lam_0", boxed)] inst_hadd_offset_offset_10_lam_0, #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_10._lam_0", boxed)] inst_hsub_offset_offset_10_lam_0;
    11: #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_11._lam_0", boxed)] inst_hadd_offset_offset_11_lam_0, #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_11._lam_0", boxed)] inst_hsub_offset_offset_11_lam_0;
    12: #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_12._lam_0", boxed)] inst_hadd_offset_offset_12_lam_0, #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_12._lam_0", boxed)] inst_hsub_offset_offset_12_lam_0;
    13: #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_13._lam_0", boxed)] inst_hadd_offset_offset_13_lam_0, #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_13._lam_0", boxed)] inst_hsub_offset_offset_13_lam_0;
    14: #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_14._lam_0", boxed)] inst_hadd_offset_offset_14_lam_0, #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_14._lam_0", boxed)] inst_hsub_offset_offset_14_lam_0;
    15: #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_15._lam_0", boxed)] inst_hadd_offset_offset_15_lam_0, #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_15._lam_0", boxed)] inst_hsub_offset_offset_15_lam_0;
    16: #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_16._lam_0", boxed)] inst_hadd_offset_offset_16_lam_0, #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_16._lam_0", boxed)] inst_hsub_offset_offset_16_lam_0;
    17: #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_17._lam_0", boxed)] inst_hadd_offset_offset_17_lam_0, #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_17._lam_0", boxed)] inst_hsub_offset_offset_17_lam_0;
    18: #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_18._lam_0", boxed)] inst_hadd_offset_offset_18_lam_0, #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_18._lam_0", boxed)] inst_hsub_offset_offset_18_lam_0;
    19: #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_19._lam_0", boxed)] inst_hadd_offset_offset_19_lam_0, #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_19._lam_0", boxed)] inst_hsub_offset_offset_19_lam_0;
    20: #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_20._lam_0", boxed)] inst_hadd_offset_offset_20_lam_0, #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_20._lam_0", boxed)] inst_hsub_offset_offset_20_lam_0;
    21: inst_hadd_offset_offset_21_lam_0, inst_hsub_offset_offset_21_lam_0;
    22: #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_22._lam_0", boxed)] inst_hadd_offset_offset_22_lam_0, #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_22._lam_0", boxed)] inst_hsub_offset_offset_22_lam_0;
    23: #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_23._lam_0", boxed)] inst_hadd_offset_offset_23_lam_0, #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_23._lam_0", boxed)] inst_hsub_offset_offset_23_lam_0;
    24: #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_24._lam_0", boxed)] inst_hadd_offset_offset_24_lam_0, #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_24._lam_0", boxed)] inst_hsub_offset_offset_24_lam_0;
    25: #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_25._lam_0", boxed)] inst_hadd_offset_offset_25_lam_0, #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_25._lam_0", boxed)] inst_hsub_offset_offset_25_lam_0;
    26: #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_26._lam_0", boxed)] inst_hadd_offset_offset_26_lam_0, #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_26._lam_0", boxed)] inst_hsub_offset_offset_26_lam_0;
    27: inst_hadd_offset_offset_27_lam_0, inst_hsub_offset_offset_27_lam_0;
    28: #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_28._lam_0", boxed)] inst_hadd_offset_offset_28_lam_0, #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_28._lam_0", boxed)] inst_hsub_offset_offset_28_lam_0;
    29: #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_29._lam_0", boxed)] inst_hadd_offset_offset_29_lam_0, #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_29._lam_0", boxed)] inst_hsub_offset_offset_29_lam_0;
    30: #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_30._lam_0", boxed)] inst_hadd_offset_offset_30_lam_0, #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_30._lam_0", boxed)] inst_hsub_offset_offset_30_lam_0;
    31: #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_31._lam_0", boxed)] inst_hadd_offset_offset_31_lam_0, #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_31._lam_0", boxed)] inst_hsub_offset_offset_31_lam_0;
    32: #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_32._lam_0", boxed)] inst_hadd_offset_offset_32_lam_0, #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_32._lam_0", boxed)] inst_hsub_offset_offset_32_lam_0;
    33: #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_33._lam_0", boxed)] inst_hadd_offset_offset_33_lam_0, #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_33._lam_0", boxed)] inst_hsub_offset_offset_33_lam_0;
    34: #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_34._lam_0", boxed)] inst_hadd_offset_offset_34_lam_0, #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_34._lam_0", boxed)] inst_hsub_offset_offset_34_lam_0;
    35: #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_35._lam_0", boxed)] inst_hadd_offset_offset_35_lam_0, #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_35._lam_0", boxed)] inst_hsub_offset_offset_35_lam_0;
    36: #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_36._lam_0", boxed)] inst_hadd_offset_offset_36_lam_0, #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_36._lam_0", boxed)] inst_hsub_offset_offset_36_lam_0;
    37: #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_37._lam_0", boxed)] inst_hadd_offset_offset_37_lam_0, #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_37._lam_0", boxed)] inst_hsub_offset_offset_37_lam_0;
    38: #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_38._lam_0", boxed)] inst_hadd_offset_offset_38_lam_0, #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_38._lam_0", boxed)] inst_hsub_offset_offset_38_lam_0;
    39: #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_39._lam_0", boxed)] inst_hadd_offset_offset_39_lam_0, #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_39._lam_0", boxed)] inst_hsub_offset_offset_39_lam_0;
    40: #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_40._lam_0", boxed)] inst_hadd_offset_offset_40_lam_0, #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_40._lam_0", boxed)] inst_hsub_offset_offset_40_lam_0;
    41: #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_41._lam_0", boxed)] inst_hadd_offset_offset_41_lam_0, #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_41._lam_0", boxed)] inst_hsub_offset_offset_41_lam_0;
}

/// Field `i` of a structure object.
fn field(o: &Obj, i: usize) -> Obj {
    o.ctor().expect("a structure").field(i).clone()
}

/// The `Int` of an offset, an ordinal or a year.
fn int(o: &Obj) -> &Int {
    Int::cast_ref(o)
}

/// `Duration.toNanoseconds d`: `second * 1000000000 + nano`.
fn duration_nanos(d: &Obj) -> Int {
    let c = d.ctor().expect("a Duration");
    int(c.field(0))
        .mul(&Int::from_i64(BILLION))
        .add(int(c.field(1)))
}

/// `Duration.ofNanoseconds n`.
fn duration_of_nanos(n: Int) -> Obj {
    super::duration::of_nanoseconds_int(n).into_obj()
}

/// `x - y` of two durations (`Duration.sub`: `x + -y`, the sum of both sides' nanoseconds).
fn duration_sub(x: &Obj, y: &Obj) -> Obj {
    duration_of_nanos(duration_nanos(x).sub(&duration_nanos(y)))
}

/// `PlainTime.toNanoseconds t`: its hour, minute and second in nanoseconds, plus its nanosecond.
fn plain_time_nanos(t: &Obj) -> Int {
    let c = t.ctor().expect("a PlainTime");
    let units = [3_600 * BILLION, 60 * BILLION, BILLION, 1];
    (0..4).fold(Int::from_i64(0), |acc, i| {
        acc.add(&int(c.field(i)).mul(&Int::from_i64(units[i])))
    })
}

/// `PlainTime.ofNanoseconds n`: the seconds `n.ediv 1000000000`, then the hour of the day, the
/// minute of the hour and the second of the minute (`emod`), and the nanoseconds `n % 1000000000`.
fn plain_time_of_nanos(n: &Int) -> Obj {
    let i = Int::from_i64;
    let total = n.ediv(&i(BILLION));
    let hours = total.ediv(&i(3_600)).emod(&i(24));
    let minutes = total.emod(&i(3_600)).ediv(&i(60));
    let seconds = total.emod(&i(60));
    let nanos = n.emod(&i(BILLION));
    Obj::new_ctor(
        0,
        [
            hours.into_obj(),
            minutes.into_obj(),
            seconds.into_obj(),
            nanos.into_obj(),
        ],
        0,
    )
    .finish()
}

/// `PlainDate.toEpochDay date` (Date/PlainDate.lean): days since 1970-01-01, by eras of 400 years
/// (`tdiv`).
fn plain_date_epoch_day(date: &Obj) -> Int {
    let i = Int::from_i64;
    let c = date.ctor().expect("a PlainDate");
    let (year, m, d) = (int(c.field(0)), int(c.field(1)), int(c.field(2)));
    let gt2 = m.cmp(&i(2)) == std::cmp::Ordering::Greater;
    let y = if gt2 { year.clone() } else { year.sub(&i(1)) };
    let era_base = if y.cmp(&i(0)) != std::cmp::Ordering::Less {
        y.clone()
    } else {
        y.sub(&i(399))
    };
    let era = era_base.div(&i(400));
    let yoe = y.sub(&era.mul(&i(400)));
    let shifted = m.add(&i(if gt2 { -3 } else { 9 }));
    let doy = i(153).mul(&shifted).add(&i(2)).div(&i(5)).add(d).sub(&i(1));
    let doe = yoe
        .mul(&i(365))
        .add(&yoe.div(&i(4)))
        .sub(&yoe.div(&i(100)))
        .add(&doy);
    era.mul(&i(146_097)).add(&doe).sub(&i(719_468))
}

const MAX_PREC: usize = 1024;

/// `Repr.addAppParen f prec`: `f` in parentheses from `max_prec` on.
fn add_app_paren(f: Format, prec: &Obj) -> Format {
    if Nat::cast_ref(prec).cmp(&Nat::small(MAX_PREC)) != std::cmp::Ordering::Less {
        paren(f)
    } else {
        f
    }
}

/// `Int`'s `reprPrec i prec` (Init/Data/Repr.lean): its digits, an application in parentheses
/// when negative.
fn int_repr_prec(i: &Int, prec: &Obj) -> Format {
    let f = Format::text(LString::new(&i.to_string()));
    if i.cmp(&Int::from_i64(0)) == std::cmp::Ordering::Less {
        add_app_paren(f, prec)
    } else {
        f
    }
}

/// `Repr.addAppParen (name ++ repr d.toNanoseconds) prec` (`Timestamp`'s and `WallTime`'s
/// `reprPrec`).
fn of_nanoseconds_repr(name: &str, d: &Obj, prec: &Obj) -> Format {
    let digits = Format::text(LString::new(&duration_nanos(d).to_string()));
    add_app_paren(
        Format::append(Format::text(LString::new(name)), digits),
        prec,
    )
}

/// `Ordering` as its index (`lt`, `eq`, `gt`).
fn ordering(o: std::cmp::Ordering) -> u8 {
    match o {
        std::cmp::Ordering::Less => 0,
        std::cmp::Ordering::Equal => 1,
        std::cmp::Ordering::Greater => 2,
    }
}

// `instance : Ord PlainDate` (Date/PlainDate.lean): `compareLex (compareOn (·.year)) <|
// compareLex (compareOn (·.month)) (compareOn (·.day))`, its projections.

/// `(·.year)`.
#[lean_obj::lean_export("Std.Time.instOrdPlainDate._lam_0", boxed)]
pub fn inst_ord_plain_date_lam_0(d: &Obj) -> Obj {
    field(d, 0)
}

/// `(·.month)`.
#[lean_obj::lean_export("Std.Time.instOrdPlainDate._lam_1", boxed)]
pub fn inst_ord_plain_date_lam_1(d: &Obj) -> Obj {
    field(d, 1)
}

/// `(·.day)`.
#[lean_obj::lean_export("Std.Time.instOrdPlainDate._lam_2", boxed)]
pub fn inst_ord_plain_date_lam_2(d: &Obj) -> Obj {
    field(d, 2)
}

// `instance : Ord PlainDateTime` (DateTime/PlainDateTime.lean): `compareLex (compareOn (·.date))
// (compareOn (·.time))`, its projections.

/// `(·.date)`.
#[lean_obj::lean_export("Std.Time.instOrdPlainDateTime._lam_0", boxed)]
pub fn inst_ord_plain_date_time_lam_0(dt: &Obj) -> Obj {
    field(dt, 0)
}

/// `(·.time)`.
#[lean_obj::lean_export("Std.Time.instOrdPlainDateTime._lam_1", boxed)]
pub fn inst_ord_plain_date_time_lam_1(dt: &Obj) -> Obj {
    field(dt, 1)
}

// `instance : Ord PlainTime` (Time/PlainTime.lean): `compareLex (compareOn (·.hour)) <| ...
// (compareOn (·.nanosecond))`, its projections.

/// `(·.hour)`.
#[lean_obj::lean_export("Std.Time.instOrdPlainTime._lam_0", boxed)]
pub fn inst_ord_plain_time_lam_0(t: &Obj) -> Obj {
    field(t, 0)
}

/// `(·.minute)`.
#[lean_obj::lean_export("Std.Time.instOrdPlainTime._lam_1", boxed)]
pub fn inst_ord_plain_time_lam_1(t: &Obj) -> Obj {
    field(t, 1)
}

/// `(·.second)`.
#[lean_obj::lean_export("Std.Time.instOrdPlainTime._lam_2", boxed)]
pub fn inst_ord_plain_time_lam_2(t: &Obj) -> Obj {
    field(t, 2)
}

/// `(·.nanosecond)`.
#[lean_obj::lean_export("Std.Time.instOrdPlainTime._lam_3", boxed)]
pub fn inst_ord_plain_time_lam_3(t: &Obj) -> Obj {
    field(t, 3)
}

// `instance : Ord Duration` (Duration.lean): `compareLex (compareOn (·.second)) (compareOn
// (·.nano))`, its projections.

/// `(·.second)`.
#[lean_obj::lean_export("Std.Time.instOrdDuration._lam_0", boxed)]
pub fn inst_ord_duration_lam_0(d: &Obj) -> Obj {
    field(d, 0)
}

/// `(·.nano)`.
#[lean_obj::lean_export("Std.Time.instOrdDuration._lam_1", boxed)]
pub fn inst_ord_duration_lam_1(d: &Obj) -> Obj {
    field(d, 1)
}

/// `instance : Ord Timestamp`'s `compareOn (·.val)` (DateTime/Timestamp.lean): the timestamp is
/// its duration.
#[lean_obj::lean_export("Std.Time.instOrdTimestamp._lam_0", boxed)]
pub fn inst_ord_timestamp_lam_0(t: &Obj) -> Obj {
    t.clone()
}

/// `instance : Ord WallTime`'s `compareOn (·.val)` (DateTime/WallTime.lean): the wall time is its
/// duration.
#[lean_obj::lean_export("Std.Time.instOrdWallTime._lam_0", boxed)]
pub fn inst_ord_wall_time_lam_0(t: &Obj) -> Obj {
    t.clone()
}

/// `instance : Ord TimeZone.Offset`'s `compareOn (·.second)` (Zoned/TimeZone.lean): the offset is
/// its seconds.
#[lean_obj::lean_export("Std.Time.TimeZone.instOrdOffset._lam_0", boxed)]
pub fn time_zone_inst_ord_offset_lam_0(o: &Obj) -> Obj {
    o.clone()
}

/// `instance : Ord HourMarker` (Time/HourMarker.lean): `am` before `pm`.
#[lean_obj::lean_export("Std.Time.instOrdHourMarker._lam_0", boxed)]
pub fn inst_ord_hour_marker_lam_0(a: u8, b: u8) -> u8 {
    ordering(a.cmp(&b))
}

/// `instance : ToString Era` (Date/Unit/Year.lean): `BCE`, `CE`.
#[lean_obj::lean_export("Std.Time.Year.instToStringEra._lam_0", boxed)]
pub fn year_inst_to_string_era_lam_0(e: u8) -> Obj {
    LString::new(if e == 0 { "BCE" } else { "CE" }).into_obj()
}

/// `instance : HSub Timestamp Timestamp Duration`'s `hSub x y := x.val - y.val`
/// (DateTime/Timestamp.lean).
#[lean_obj::lean_export("Std.Time.Timestamp.instHSubDuration_1._lam_0", boxed)]
pub fn timestamp_inst_hsub_duration_1_lam_0(x: &Obj, y: &Obj) -> Obj {
    duration_sub(x, y)
}

/// `instance : HSub WallTime WallTime Duration`'s `hSub x y := x.val - y.val`
/// (DateTime/WallTime.lean).
#[lean_obj::lean_export("Std.Time.WallTime.instHSubDuration_1._lam_0", boxed)]
pub fn wall_time_inst_hsub_duration_1_lam_0(x: &Obj, y: &Obj) -> Obj {
    duration_sub(x, y)
}

/// `instance : HSub (DateTime tz) (DateTime tz) Duration`'s `hSub x y := x.toTimestamp -
/// y.toTimestamp` (Zoned/DateTime.lean).
#[lean_obj::lean_export("Std.Time.DateTime.instHSubDuration._lam_0", boxed)]
pub fn date_time_inst_hsub_duration_lam_0(x: &Obj, y: &Obj) -> Obj {
    duration_sub(&field(x, 0), &field(y, 0))
}

/// `instance : HSub PlainDate PlainDate Duration`'s `hSub x y := x.toWallTime - y.toWallTime`
/// (DateTime/PlainDateTime.lean): a date's wall time is its epoch day in seconds.
#[lean_obj::lean_export("Std.Time.PlainDate.instHSubDuration._lam_0")]
pub fn plain_date_inst_hsub_duration_lam_0(x: Obj, y: Obj) -> Obj {
    let days = plain_date_epoch_day(&x).sub(&plain_date_epoch_day(&y));
    duration_of_nanos(days.mul(&Int::from_i64(86_400 * BILLION)))
}

/// `instance : HMul Int Duration Duration`'s `hMul i d := Duration.ofNanoseconds
/// (d.toNanoseconds * i)` (Duration.lean).
#[lean_obj::lean_export("Std.Time.Duration.instHMulInt._lam_0", boxed)]
pub fn duration_inst_hmul_int_lam_0(i: &Obj, d: &Obj) -> Obj {
    duration_of_nanos(duration_nanos(d).mul(int(i)))
}

/// `instance : HMul Duration Int Duration`'s `hMul d i` (Duration.lean), as above.
#[lean_obj::lean_export("Std.Time.Duration.instHMulInt_1._lam_0", boxed)]
pub fn duration_inst_hmul_int_1_lam_0(d: &Obj, i: &Obj) -> Obj {
    duration_of_nanos(duration_nanos(d).mul(int(i)))
}

/// `instance : HAdd PlainTime Duration PlainTime`'s `hAdd pt d := PlainTime.ofNanoseconds
/// (d.toNanoseconds + pt.toNanoseconds)` (Duration.lean).
#[lean_obj::lean_export("Std.Time.Duration.instHAddPlainTime._lam_0", boxed)]
pub fn duration_inst_hadd_plain_time_lam_0(pt: &Obj, d: &Obj) -> Obj {
    plain_time_of_nanos(&duration_nanos(d).add(&plain_time_nanos(pt)))
}

/// `instance : HSub PlainTime Duration PlainTime`'s `hSub pt d := PlainTime.ofNanoseconds
/// (pt.toNanoseconds - d.toNanoseconds)` (Duration.lean).
#[lean_obj::lean_export("Std.Time.Duration.instHSubPlainTime._lam_0", boxed)]
pub fn duration_inst_hsub_plain_time_lam_0(pt: &Obj, d: &Obj) -> Obj {
    plain_time_of_nanos(&plain_time_nanos(pt).sub(&duration_nanos(d)))
}

/// `instance : Repr Timestamp`'s `reprPrec s := Repr.addAppParen ("Timestamp.ofNanoseconds " ++
/// repr s.val.toNanoseconds)` (DateTime/Timestamp.lean).
#[lean_obj::lean_export("Std.Time.instReprTimestamp_1._lam_0", boxed)]
pub fn inst_repr_timestamp_1_lam_0(s: Obj, prec: &Obj) -> Obj {
    of_nanoseconds_repr("Timestamp.ofNanoseconds ", &s, prec).into_obj()
}

/// `instance : Repr WallTime`'s `reprPrec s := Repr.addAppParen ("WallTime.ofNanoseconds " ++
/// repr s.val.toNanoseconds)` (DateTime/WallTime.lean).
#[lean_obj::lean_export("Std.Time.instReprWallTime_1._lam_0", boxed)]
pub fn inst_repr_wall_time_1_lam_0(s: Obj, prec: &Obj) -> Obj {
    of_nanoseconds_repr("WallTime.ofNanoseconds ", &s, prec).into_obj()
}

/// `instance : Repr PlainDate`'s `reprPrec data := Repr.addAppParen ("date(\"" ++
/// toLeanDateString data ++ "\")")` (Format.lean).
#[lean_obj::lean_export("Std.Time.PlainDate.instRepr._lam_0", boxed)]
pub fn plain_date_inst_repr_lam_0(data: Obj, prec: &Obj) -> Obj {
    use lean_types::lean_std::time::date::plain_date::PlainDate;
    let s = super::format::to_lean_date_string(PlainDate::from_obj(data));
    let text = Format::text(LString::new(&format!("date(\"{}\")", s.as_str())));
    add_app_paren(text, prec).into_obj()
}

/// The `Repr` of the units over an `Int` (Std/Time/Date/Unit, Std/Time/Time/Unit): the lambda of each
/// `deriving Repr` on a `def` whose instance is the `Int`'s `reprPrec` (`Bounded.LE lo hi`'s and
/// `UnitVal n`'s `reprPrec x := reprPrec x.val`, Std/Time/Internal; `Year.Offset` and `Month.Offset`
/// are `Int`): `Day.Ordinal`, `Month.Ordinal`, `Week.Offset`, `Weekday.Ordinal`, `Year.Offset`,
/// `Hour.Ordinal`, `Millisecond.Ordinal`, `Minute.Ordinal`, `Nanosecond.Ordinal`, `Second.Offset`
/// (Lean's compiler shares one lambda among a module's identical instances).
#[lean_obj::lean_export("Std.Time.Internal.Bounded.instRepr._redArg._lam_0", boxed)]
#[lean_obj::lean_export("Std.Time.Second.instReprOffset._lam_0", boxed)]
#[lean_obj::lean_export("Std.Time.Minute.instReprOrdinal._lam_0", boxed)]
#[lean_obj::lean_export("Std.Time.Millisecond.instReprOrdinal._lam_0", boxed)]
#[lean_obj::lean_export("Std.Time.Hour.instReprOrdinal._lam_0", boxed)]
#[lean_obj::lean_export("Std.Time.Year.instReprOffset._lam_0", boxed)]
#[lean_obj::lean_export("Std.Time.Weekday.instReprOrdinal._lam_0", boxed)]
#[lean_obj::lean_export("Std.Time.Week.instReprOffset._lam_0", boxed)]
#[lean_obj::lean_export("Std.Time.Month.instReprOrdinal._lam_0", boxed)]
#[lean_obj::lean_export("Std.Time.Day.instReprOrdinal._lam_0", boxed)]
#[lean_obj::lean_export("Std.Time.Nanosecond.instReprOrdinal._lam_0", boxed)]
pub fn int_unit_inst_repr_lam_0(n: &Obj, prec: &Obj) -> Obj {
    int_repr_prec(int(n), prec).into_obj()
}

/// `Second.instReprOrdinal`'s `reprPrec r := reprPrec r.val` (`_redArg._lam_0`): the `Int`'s, a function of
/// its own (one Rust function per module: `Second.instReprOffset._lam_0` is the shared one).
#[lean_obj::lean_export("Std.Time.Second.instReprOrdinal._redArg._lam_0", boxed)]
pub fn second_inst_repr_ordinal_lam_0(n: &Obj, prec: &Obj) -> Obj {
    int_unit_inst_repr_lam_0(n, prec)
}

lean_obj::import! {
    /// `Bounded.instRepr`'s closure, over its `reprPrec` (`_redArg._lam_0`).
    pap fn bounded_inst_repr_closure() -> lean_obj::closure::Closure = "l_Std_Time_Internal_Bounded_instRepr___redArg___lam__0___boxed" / 2;
    /// `Second.instReprOrdinal`'s closure, over its `reprPrec` (`_redArg._lam_0`).
    pap fn second_inst_repr_ordinal_closure() -> lean_obj::closure::Closure = "l_Std_Time_Second_instReprOrdinal___redArg___lam__0___boxed" / 2;
}

/// `instance : Repr (Bounded rel m n) where reprPrec n := reprPrec n.val` (Std/Time/Internal/Bounded.lean):
/// the `Int`'s `reprPrec`, the same closure whatever the bounds.
#[lean_obj::lean_export("Std.Time.Internal.Bounded.instRepr", erased = [0], boxed, red_arg(void), red_arg_boxed)]
pub fn bounded_inst_repr(_m: &Int, _n: &Int) -> Obj {
    bounded_inst_repr_closure().into_obj()
}

/// `instance : Repr (Ordinal leap) where reprPrec r := reprPrec r.val` (Std/Time/Time/Unit/Second.lean): the
/// `Int`'s `reprPrec`, the same closure for both `leap`s.
#[lean_obj::lean_export("Std.Time.Second.instReprOrdinal", boxed, red_arg(void), red_arg_boxed)]
pub fn second_inst_repr_ordinal(_leap: bool) -> Obj {
    second_inst_repr_ordinal_closure().into_obj()
}

/// `instance : Coe TimeZone Awareness`'s `coe := .only` (Format/Basic.lean).
#[lean_obj::lean_export("Std.Time.Awareness.instCoeTimeZone._lam_0")]
pub fn awareness_inst_coe_time_zone_lam_0(tz: Obj) -> Obj {
    Obj::new_ctor(0, [tz], 0).finish()
}

/// `instance : Coe String FormatPart`'s `coe := .string` (Format/Basic.lean).
#[lean_obj::lean_export("Std.Time.instCoeStringFormatPart._lam_0")]
pub fn inst_coe_string_format_part_lam_0(s: Obj) -> Obj {
    Obj::new_ctor(0, [s], 0).finish()
}

/// `instance : Coe Modifier FormatPart`'s `coe := .modifier` (Format/Basic.lean).
#[lean_obj::lean_export("Std.Time.instCoeModifierFormatPart._lam_0")]
pub fn inst_coe_modifier_format_part_lam_0(m: Obj) -> Obj {
    Obj::new_ctor(1, [m], 0).finish()
}

/// `compareOn (·.val)` of two `Int`-valued units, as `Ordering`.
fn int_compare(a: &Obj, b: &Obj) -> lean_types::init::data::ord::basic::Ordering {
    use lean_types::init::data::ord::basic::Ordering;
    match int(a).cmp(int(b)) {
        std::cmp::Ordering::Less => Ordering::Lt,
        std::cmp::Ordering::Equal => Ordering::Eq,
        std::cmp::Ordering::Greater => Ordering::Gt,
    }
}

macro_rules! unit_val_compares {
    ($($(#[$doc:meta])* $name:ident;)*) => {
        $(
            $(#[$doc])*
            pub fn $name(
                a: &lean_types::lean_std::time::internal::unit_val::UnitVal,
                b: &lean_types::lean_std::time::internal::unit_val::UnitVal,
            ) -> lean_types::init::data::ord::basic::Ordering {
                int_compare(a.as_obj(), b.as_obj())
            }
        )*
    };
}

unit_val_compares! {
    /// `Std.Time.Day.instOrdOffset`'s `compare` (`inferInstanceAs <| Ord (UnitVal _)`: the values').
    #[lean_obj::lean_export("Std.Time.Day.instOrdOffset._aux_1", boxed, ret_repr = u8)] day_inst_ord_offset_aux_1;
    /// `Std.Time.Hour.instOrdOffset`'s `compare`, as above.
    #[lean_obj::lean_export("Std.Time.Hour.instOrdOffset._aux_1", boxed, ret_repr = u8)] hour_inst_ord_offset_aux_1;
    /// `Std.Time.Millisecond.instOrdOffset`'s `compare`, as above.
    #[lean_obj::lean_export("Std.Time.Millisecond.instOrdOffset._aux_1", boxed, ret_repr = u8)] millisecond_inst_ord_offset_aux_1;
    /// `Std.Time.Minute.instOrdOffset`'s `compare`, as above.
    #[lean_obj::lean_export("Std.Time.Minute.instOrdOffset._aux_1", boxed, ret_repr = u8)] minute_inst_ord_offset_aux_1;
    /// `Std.Time.Nanosecond.instOrdOffset`'s `compare`, as above.
    #[lean_obj::lean_export("Std.Time.Nanosecond.instOrdOffset._aux_1", boxed, ret_repr = u8)] nanosecond_inst_ord_offset_aux_1;
    /// `Std.Time.Week.instOrdOffset`'s `compare`, as above.
    #[lean_obj::lean_export("Std.Time.Week.instOrdOffset._aux_1", boxed, ret_repr = u8)] week_inst_ord_offset_aux_1;
}

/// `Std.Time.Month.instOrdOffset`'s `compare` (`inferInstanceAs <| Ord Int`).
#[lean_obj::lean_export("Std.Time.Month.instOrdOffset._aux_1", boxed, ret_repr = u8)]
pub fn month_inst_ord_offset_aux_1(
    a: &Int,
    b: &Int,
) -> lean_types::init::data::ord::basic::Ordering {
    int_compare(a.as_obj(), b.as_obj())
}

macro_rules! bounded_compares {
    ($($(#[$doc:meta])* $name:ident;)*) => {
        $(
            $(#[$doc])*
            pub fn $name(a: &Obj, b: &Obj) -> lean_types::init::data::ord::basic::Ordering {
                int_compare(a, b)
            }
        )*
    };
}

bounded_compares! {
    /// `Std.Time.Millisecond.instOrdOrdinal`'s `compare` (`inferInstanceAs <| Ord (Bounded.LE ..)`:
    /// the values').
    #[lean_obj::lean_export("Std.Time.Millisecond.instOrdOrdinal._aux_1", boxed, ret_repr = u8)] millisecond_inst_ord_ordinal_aux_1;
    /// `Std.Time.Month.instOrdQuarter`'s `compare`, as above.
    #[lean_obj::lean_export("Std.Time.Month.instOrdQuarter._aux_1", boxed, ret_repr = u8)] month_inst_ord_quarter_aux_1;
    /// `Std.Time.Nanosecond.Ordinal.instOrdOfDay`'s `compare`, as above.
    #[lean_obj::lean_export("Std.Time.Nanosecond.Ordinal.instOrdOfDay._aux_1", boxed, ret_repr = u8)] nanosecond_ordinal_inst_ord_of_day_aux_1;
    /// `Std.Time.Week.instOrdOrdinal`'s `compare`, as above.
    #[lean_obj::lean_export("Std.Time.Week.instOrdOrdinal._aux_1", boxed, ret_repr = u8)] week_inst_ord_ordinal_aux_1;
    /// `Std.Time.Week.Aligned.instOrdOrdinal`'s `compare`, as above.
    #[lean_obj::lean_export("Std.Time.Week.Aligned.instOrdOrdinal._aux_1", boxed, ret_repr = u8)] week_aligned_inst_ord_ordinal_aux_1;
    /// `Std.Time.Week.OfYear.instOrdOrdinal`'s `compare`, as above.
    #[lean_obj::lean_export("Std.Time.Week.OfYear.instOrdOrdinal._aux_1", boxed, ret_repr = u8)] week_of_year_inst_ord_ordinal_aux_1;
}

/// `instance : Repr PlainTime`'s `reprPrec data := Repr.addAppParen ("time(\"" ++
/// toLeanTime24Hour data ++ "\")")` (Format.lean).
#[lean_obj::lean_export("Std.Time.PlainTime.instRepr._lam_0", boxed)]
pub fn plain_time_inst_repr_lam_0(data: Obj, prec: &Obj) -> Obj {
    use lean_types::lean_std::time::time::plain_time::PlainTime;
    let s = super::format::to_lean_time24_hour(PlainTime::from_obj(data));
    let text = Format::text(LString::new(&format!("time(\"{}\")", s.as_str())));
    add_app_paren(text, prec).into_obj()
}

/// `instance : Repr PlainDateTime`'s `reprPrec data := Repr.addAppParen ("datetime(\"" ++
/// toLeanDateTimeString data ++ "\")")` (Format.lean).
#[lean_obj::lean_export("Std.Time.PlainDateTime.instRepr._lam_0", boxed)]
pub fn plain_date_time_inst_repr_lam_0(data: Obj, prec: &Obj) -> Obj {
    use lean_types::lean_std::time::date_time::plain_date_time::PlainDateTime;
    let s = super::format::to_lean_date_time_string(PlainDateTime::from_obj(data));
    let text = Format::text(LString::new(&format!("datetime(\"{}\")", s.as_str())));
    add_app_paren(text, prec).into_obj()
}

/// `instance : Repr DateTime`'s `reprPrec data := Repr.addAppParen ("zoned(\"" ++
/// toLeanDateTimeWithZoneString data ++ "\")")` (Format.lean).
#[lean_obj::lean_export("Std.Time.DateTime.instRepr._lam_0", boxed)]
pub fn date_time_inst_repr_lam_0(data: Obj, prec: &Obj) -> Obj {
    use lean_types::lean_std::time::date_time::DateTime;
    let s = super::format::to_lean_date_time_with_zone_string(DateTime::from_obj(data));
    let text = Format::text(LString::new(&format!("zoned(\"{}\")", s.as_str())));
    add_app_paren(text, prec).into_obj()
}

/// `instance : Inhabited DateTime`'s date thunk (`Thunk.mk Inhabited.default`, DateTime.lean;
/// `instInhabitedDateTime._private_1._lam_0`): `PlainDateTime`'s `default`, whatever the unit.
#[lean_obj::lean_export("Std.Time.instInhabitedDateTime._private_1._lam_0")]
pub fn inst_inhabited_date_time_private_1_lam_0(_unit: Obj) -> Obj {
    crate::gen_constants::c_l_std_time_instinhabitedplaindatetime_default()
}

/// `Duration.toNanoseconds y` as a `Nanosecond.Offset` (a unit value is its `Int`).
fn duration_nanos_offset(y: &Obj) -> lean_types::lean_std::time::internal::unit_val::UnitVal {
    lean_types::lean_std::time::internal::unit_val::UnitVal::from_obj(duration_nanos(y).into_obj())
}

/// `instance : HAdd DateTime Duration DateTime`'s `hAdd x y := x.addNanoseconds y.toNanoseconds`
/// (DateTime.lean).
#[lean_obj::lean_export("Std.Time.DateTime.instHAddDuration._lam_0", boxed)]
pub fn date_time_inst_hadd_duration_lam_0(x: Obj, y: &Obj) -> Obj {
    use lean_types::lean_std::time::date_time::DateTime;
    super::calendar::date_time_add_nanoseconds(DateTime::from_obj(x), &duration_nanos_offset(y))
        .into_obj()
}

/// `instance : HSub DateTime Duration DateTime`'s `hSub x y := x.subNanoseconds y.toNanoseconds`
/// (DateTime.lean; `instHSubDuration_1`, after `HSub DateTime DateTime Duration`).
#[lean_obj::lean_export("Std.Time.DateTime.instHSubDuration_1._lam_0", boxed)]
pub fn date_time_inst_hsub_duration_1_lam_0(x: Obj, y: &Obj) -> Obj {
    use lean_types::lean_std::time::date_time::DateTime;
    super::calendar::date_time_sub_nanoseconds(DateTime::from_obj(x), &duration_nanos_offset(y))
        .into_obj()
}

/// `instance : HAdd PlainDateTime Duration PlainDateTime`'s `hAdd x y := addNanoseconds x
/// y.toNanoseconds` (DateTime/PlainDateTime.lean).
#[lean_obj::lean_export("Std.Time.PlainDateTime.instHAddDuration._lam_0", boxed)]
pub fn plain_date_time_inst_hadd_duration_lam_0(x: Obj, y: &Obj) -> Obj {
    use lean_types::lean_std::time::date_time::plain_date_time::PlainDateTime;
    super::calendar::plain_date_time_add_nanoseconds(
        PlainDateTime::from_obj(x),
        &duration_nanos_offset(y),
    )
    .into_obj()
}

/// `instance : HSub PlainDateTime PlainDateTime Duration`'s `hSub x y := x.toWallTime -
/// y.toWallTime` (DateTime/PlainDateTime.lean).
#[lean_obj::lean_export("Std.Time.PlainDateTime.instHSubDuration._lam_0")]
pub fn plain_date_time_inst_hsub_duration_lam_0(x: Obj, y: Obj) -> Obj {
    use lean_types::lean_std::time::date_time::plain_date_time::PlainDateTime;
    let wall = |o: Obj| super::date_time::plain_date_time_to_wall(&PlainDateTime::from_obj(o));
    let d = wall(x) - wall(y);
    let b = i128::from(BILLION);
    let n = Int::from_i64((d / b) as i64)
        .mul(&Int::from_i64(BILLION))
        .add(&Int::from_i64((d % b) as i64));
    duration_of_nanos(n)
}

/// `instance : ToString Duration` (Duration.lean): the sign, the seconds, the nanoseconds after a
/// point (nine digits, `leftPad`) unless they are zero, then `s`.
#[lean_obj::lean_export("Std.Time.instToStringDuration._lam_0")]
pub fn inst_to_string_duration_lam_0(s: Obj) -> Obj {
    use std::cmp::Ordering;
    let c = s.ctor().expect("a Duration");
    let (secs, nanos) = (int(c.field(0)).clone(), int(c.field(1)).clone());
    let zero = Int::from_i64(0);
    let (sign, secs, nanos) = if secs.cmp(&zero) == Ordering::Greater {
        ("", secs, nanos)
    } else if secs.cmp(&zero) == Ordering::Less || nanos.cmp(&zero) == Ordering::Less {
        ("-", zero.sub(&secs), zero.sub(&nanos))
    } else {
        ("", secs, nanos)
    };
    let mut out = format!("{sign}{}", secs.to_string());
    if int(c.field(1)).cmp(&zero) != Ordering::Equal {
        let digits = nanos.to_string();
        out.push('.');
        out.push_str(&"0".repeat(9usize.saturating_sub(digits.chars().count())));
        out.push_str(&digits);
    }
    out.push('s');
    LString::new(&out).into_obj()
}

/// `instance : Repr Duration`'s `reprPrec s := reprPrec (toString s)` (Duration.lean;
/// `instReprDuration_1`): the string's `Repr`, its quoted text.
#[lean_obj::lean_export("Std.Time.instReprDuration_1._lam_0", boxed)]
pub fn inst_repr_duration_1_lam_0(s: Obj, _prec: &Obj) -> Obj {
    let text = LString::from_obj(inst_to_string_duration_lam_0(s));
    Format::text(crate::core_data::init::data::repr::string_quote(text)).into_obj()
}
