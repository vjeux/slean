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

/// `instance : HMul Nat Duration Duration`'s `hMul i d` (Lean v4.37, Duration.lean), as above.
#[lean_obj::lean_export("Std.Time.Duration.instHMulNat._lam_0", boxed)]
pub fn duration_inst_hmul_nat_lam_0(i: Obj, d: &Obj) -> Obj {
    duration_of_nanos(duration_nanos(d).mul(&Int::of_nat(Nat::cast_ref(&i))))
}

/// `instance : HMul Duration Nat Duration`'s `hMul d i` (Lean v4.37, Duration.lean), as above.
#[lean_obj::lean_export("Std.Time.Duration.instHMulNat_1._lam_0", boxed)]
pub fn duration_inst_hmul_nat_1_lam_0(d: &Obj, i: Obj) -> Obj {
    duration_of_nanos(duration_nanos(d).mul(&Int::of_nat(Nat::cast_ref(&i))))
}

/// `instance : HDiv Duration Int Duration`'s `hDiv d i := Duration.ofNanoseconds
/// (d.toNanoseconds.val.tdiv i)` (Lean v4.37, Duration.lean): rounded toward zero.
#[lean_obj::lean_export("Std.Time.Duration.instHDivInt._lam_0", boxed)]
pub fn duration_inst_hdiv_int_lam_0(d: &Obj, i: &Obj) -> Obj {
    duration_of_nanos(duration_nanos(d).div(int(i)))
}

/// `instance : HDiv Duration Nat Duration`'s `hDiv d i` (Lean v4.37, Duration.lean), as above.
#[lean_obj::lean_export("Std.Time.Duration.instHDivNat._lam_0", boxed)]
pub fn duration_inst_hdiv_nat_lam_0(d: &Obj, i: Obj) -> Obj {
    duration_of_nanos(duration_nanos(d).div(&Int::of_nat(Nat::cast_ref(&i))))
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

/// A unit's offset of the `Int` `v` (`UnitVal.mk`: the value itself at run time).
fn offset_of(v: Int) -> Obj {
    v.into_obj()
}

macro_rules! unit_val_scalings {
    ($($(#[$attr:meta])* $name:ident = $op:ident;)*) => {
        $(unit_val_scaling!($op, $(#[$attr])* $name);)*
    };
}

/// One unit's `HMul` or `HDiv` instance function, by its operation: an offset times an `Int` or a
/// `Nat` (on either side), or divided by one, rounding toward zero (`Int.tdiv`).
macro_rules! unit_val_scaling {
    (int_times, $(#[$attr:meta])* $name:ident) => {
        $(#[$attr])*
        pub fn $name(n: &Obj, x: &Obj) -> Obj {
            offset_of(int(n).mul(int(x)))
        }
    };
    (times_int, $(#[$attr:meta])* $name:ident) => {
        $(#[$attr])*
        pub fn $name(x: &Obj, n: &Obj) -> Obj {
            offset_of(int(x).mul(int(n)))
        }
    };
    (nat_times, $(#[$attr:meta])* $name:ident) => {
        $(#[$attr])*
        pub fn $name(n: Obj, x: &Obj) -> Obj {
            offset_of(Int::of_nat(Nat::cast_ref(&n)).mul(int(x)))
        }
    };
    (times_nat, $(#[$attr:meta])* $name:ident) => {
        $(#[$attr])*
        pub fn $name(x: &Obj, n: Obj) -> Obj {
            offset_of(int(x).mul(&Int::of_nat(Nat::cast_ref(&n))))
        }
    };
    (div_int, $(#[$attr:meta])* $name:ident) => {
        $(#[$attr])*
        pub fn $name(x: &Obj, n: &Obj) -> Obj {
            offset_of(int(x).div(int(n)))
        }
    };
    (div_nat, $(#[$attr:meta])* $name:ident) => {
        $(#[$attr])*
        pub fn $name(x: &Obj, n: Obj) -> Obj {
            offset_of(int(x).div(&Int::of_nat(Nat::cast_ref(&n))))
        }
    };
}

// Lean v4.37's `HMul` and `HDiv` instances of each unit's `Offset` (Date/Unit/Day.lean,
// Date/Unit/Week.lean, Time/Unit/Hour.lean, Millisecond.lean, Minute.lean, Nanosecond.lean,
// Second.lean: `inferInstanceAs <| HMul Int (UnitVal _) (UnitVal _)` and the like, over
// Internal/UnitVal.lean's `hMul n x := ⟨n * x.val⟩`, `hMul x n := ⟨x.val * n⟩` and `hDiv x n :=
// ⟨x.val.tdiv n⟩`, a `Nat` as its `Int`): the instances' `_aux_1` functions, which the instances
// close over (`lean_consts`).
unit_val_scalings! {
    #[lean_obj::lean_export("Std.Time.Day.instHMulIntOffset._aux_1", boxed)] day_inst_hmul_int_offset_aux_1 = int_times;
    #[lean_obj::lean_export("Std.Time.Day.instHMulOffsetInt._aux_1", boxed)] day_inst_hmul_offset_int_aux_1 = times_int;
    #[lean_obj::lean_export("Std.Time.Day.instHMulNatOffset._aux_1", boxed)] day_inst_hmul_nat_offset_aux_1 = nat_times;
    #[lean_obj::lean_export("Std.Time.Day.instHMulOffsetNat._aux_1", boxed)] day_inst_hmul_offset_nat_aux_1 = times_nat;
    #[lean_obj::lean_export("Std.Time.Day.instHDivOffsetInt._aux_1", boxed)] day_inst_hdiv_offset_int_aux_1 = div_int;
    #[lean_obj::lean_export("Std.Time.Day.instHDivOffsetNat._aux_1", boxed)] day_inst_hdiv_offset_nat_aux_1 = div_nat;
    #[lean_obj::lean_export("Std.Time.Hour.instHMulIntOffset._aux_1", boxed)] hour_inst_hmul_int_offset_aux_1 = int_times;
    #[lean_obj::lean_export("Std.Time.Hour.instHMulOffsetInt._aux_1", boxed)] hour_inst_hmul_offset_int_aux_1 = times_int;
    #[lean_obj::lean_export("Std.Time.Hour.instHMulNatOffset._aux_1", boxed)] hour_inst_hmul_nat_offset_aux_1 = nat_times;
    #[lean_obj::lean_export("Std.Time.Hour.instHMulOffsetNat._aux_1", boxed)] hour_inst_hmul_offset_nat_aux_1 = times_nat;
    #[lean_obj::lean_export("Std.Time.Hour.instHDivOffsetInt._aux_1", boxed)] hour_inst_hdiv_offset_int_aux_1 = div_int;
    #[lean_obj::lean_export("Std.Time.Hour.instHDivOffsetNat._aux_1", boxed)] hour_inst_hdiv_offset_nat_aux_1 = div_nat;
    #[lean_obj::lean_export("Std.Time.Millisecond.instHMulIntOffset._aux_1", boxed)] millisecond_inst_hmul_int_offset_aux_1 = int_times;
    #[lean_obj::lean_export("Std.Time.Millisecond.instHMulOffsetInt._aux_1", boxed)] millisecond_inst_hmul_offset_int_aux_1 = times_int;
    #[lean_obj::lean_export("Std.Time.Millisecond.instHMulNatOffset._aux_1", boxed)] millisecond_inst_hmul_nat_offset_aux_1 = nat_times;
    #[lean_obj::lean_export("Std.Time.Millisecond.instHMulOffsetNat._aux_1", boxed)] millisecond_inst_hmul_offset_nat_aux_1 = times_nat;
    #[lean_obj::lean_export("Std.Time.Millisecond.instHDivOffsetInt._aux_1", boxed)] millisecond_inst_hdiv_offset_int_aux_1 = div_int;
    #[lean_obj::lean_export("Std.Time.Millisecond.instHDivOffsetNat._aux_1", boxed)] millisecond_inst_hdiv_offset_nat_aux_1 = div_nat;
    #[lean_obj::lean_export("Std.Time.Minute.instHMulIntOffset._aux_1", boxed)] minute_inst_hmul_int_offset_aux_1 = int_times;
    #[lean_obj::lean_export("Std.Time.Minute.instHMulOffsetInt._aux_1", boxed)] minute_inst_hmul_offset_int_aux_1 = times_int;
    #[lean_obj::lean_export("Std.Time.Minute.instHMulNatOffset._aux_1", boxed)] minute_inst_hmul_nat_offset_aux_1 = nat_times;
    #[lean_obj::lean_export("Std.Time.Minute.instHMulOffsetNat._aux_1", boxed)] minute_inst_hmul_offset_nat_aux_1 = times_nat;
    #[lean_obj::lean_export("Std.Time.Minute.instHDivOffsetInt._aux_1", boxed)] minute_inst_hdiv_offset_int_aux_1 = div_int;
    #[lean_obj::lean_export("Std.Time.Minute.instHDivOffsetNat._aux_1", boxed)] minute_inst_hdiv_offset_nat_aux_1 = div_nat;
    #[lean_obj::lean_export("Std.Time.Nanosecond.instHMulIntOffset._aux_1", boxed)] nanosecond_inst_hmul_int_offset_aux_1 = int_times;
    #[lean_obj::lean_export("Std.Time.Nanosecond.instHMulOffsetInt._aux_1", boxed)] nanosecond_inst_hmul_offset_int_aux_1 = times_int;
    #[lean_obj::lean_export("Std.Time.Nanosecond.instHMulNatOffset._aux_1", boxed)] nanosecond_inst_hmul_nat_offset_aux_1 = nat_times;
    #[lean_obj::lean_export("Std.Time.Nanosecond.instHMulOffsetNat._aux_1", boxed)] nanosecond_inst_hmul_offset_nat_aux_1 = times_nat;
    #[lean_obj::lean_export("Std.Time.Nanosecond.instHDivOffsetInt._aux_1", boxed)] nanosecond_inst_hdiv_offset_int_aux_1 = div_int;
    #[lean_obj::lean_export("Std.Time.Nanosecond.instHDivOffsetNat._aux_1", boxed)] nanosecond_inst_hdiv_offset_nat_aux_1 = div_nat;
    #[lean_obj::lean_export("Std.Time.Second.instHMulIntOffset._aux_1", boxed)] second_inst_hmul_int_offset_aux_1 = int_times;
    #[lean_obj::lean_export("Std.Time.Second.instHMulOffsetInt._aux_1", boxed)] second_inst_hmul_offset_int_aux_1 = times_int;
    #[lean_obj::lean_export("Std.Time.Second.instHMulNatOffset._aux_1", boxed)] second_inst_hmul_nat_offset_aux_1 = nat_times;
    #[lean_obj::lean_export("Std.Time.Second.instHMulOffsetNat._aux_1", boxed)] second_inst_hmul_offset_nat_aux_1 = times_nat;
    #[lean_obj::lean_export("Std.Time.Second.instHDivOffsetInt._aux_1", boxed)] second_inst_hdiv_offset_int_aux_1 = div_int;
    #[lean_obj::lean_export("Std.Time.Second.instHDivOffsetNat._aux_1", boxed)] second_inst_hdiv_offset_nat_aux_1 = div_nat;
    #[lean_obj::lean_export("Std.Time.Week.instHMulIntOffset._aux_1", boxed)] week_inst_hmul_int_offset_aux_1 = int_times;
    #[lean_obj::lean_export("Std.Time.Week.instHMulOffsetInt._aux_1", boxed)] week_inst_hmul_offset_int_aux_1 = times_int;
    #[lean_obj::lean_export("Std.Time.Week.instHMulNatOffset._aux_1", boxed)] week_inst_hmul_nat_offset_aux_1 = nat_times;
    #[lean_obj::lean_export("Std.Time.Week.instHMulOffsetNat._aux_1", boxed)] week_inst_hmul_offset_nat_aux_1 = times_nat;
    #[lean_obj::lean_export("Std.Time.Week.instHDivOffsetInt._aux_1", boxed)] week_inst_hdiv_offset_int_aux_1 = div_int;
    #[lean_obj::lean_export("Std.Time.Week.instHDivOffsetNat._aux_1", boxed)] week_inst_hdiv_offset_nat_aux_1 = div_nat;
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
    crate::system::lean_std::time::calendar::lean_consts::c_l_std_time_instinhabitedplaindatetime_default()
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

/// v4.37's scalar instances of each offset (Date/Unit/Day.lean, Date/Unit/Week.lean,
/// Time/Unit/Hour.lean, Millisecond.lean, Minute.lean, Nanosecond.lean, Second.lean):
/// `HDiv Offset Int Offset` and `HDiv Offset Nat Offset` divide the value (`Int.tdiv`), and
/// `HMul Int Offset Offset`, `HMul Nat Offset Offset`, `HMul Offset Int Offset` and
/// `HMul Offset Nat Offset` multiply it. Their `_aux_1`s take the offset borrowed and a `Nat`
/// owned, as v4.37's compiler infers.
macro_rules! offset_scalar_ops {
    ($(
        $(#[$div_int_m:meta])* $div_int:ident,
        $(#[$div_nat_m:meta])* $div_nat:ident,
        $(#[$int_mul_m:meta])* $int_mul:ident,
        $(#[$nat_mul_m:meta])* $nat_mul:ident,
        $(#[$mul_int_m:meta])* $mul_int:ident,
        $(#[$mul_nat_m:meta])* $mul_nat:ident;
    )*) => {
        $(
            /// `instHDivOffsetInt`'s `hDiv x i`: `x.val.tdiv i`.
            $(#[$div_int_m])*
            pub fn $div_int(x: &Obj, i: &Obj) -> Obj {
                int(x).div(int(i)).into_obj()
            }
            /// `instHDivOffsetNat`'s `hDiv x n`: `x.val.tdiv n`.
            $(#[$div_nat_m])*
            pub fn $div_nat(x: &Obj, n: Obj) -> Obj {
                int(x).div(&Int::of_nat(Nat::cast_ref(&n))).into_obj()
            }
            /// `instHMulIntOffset`'s `hMul i x`: `i * x.val`.
            $(#[$int_mul_m])*
            pub fn $int_mul(i: &Obj, x: &Obj) -> Obj {
                int(i).mul(int(x)).into_obj()
            }
            /// `instHMulNatOffset`'s `hMul n x`: `n * x.val`.
            $(#[$nat_mul_m])*
            pub fn $nat_mul(n: Obj, x: &Obj) -> Obj {
                Int::of_nat(Nat::cast_ref(&n)).mul(int(x)).into_obj()
            }
            /// `instHMulOffsetInt`'s `hMul x i`: `x.val * i`.
            $(#[$mul_int_m])*
            pub fn $mul_int(x: &Obj, i: &Obj) -> Obj {
                int(x).mul(int(i)).into_obj()
            }
            /// `instHMulOffsetNat`'s `hMul x n`: `x.val * n`.
            $(#[$mul_nat_m])*
            pub fn $mul_nat(x: &Obj, n: Obj) -> Obj {
                int(x).mul(&Int::of_nat(Nat::cast_ref(&n))).into_obj()
            }
        )*
    };
}

offset_scalar_ops! {
    #[lean_obj::lean_export("Std.Time.Day.instHDivOffsetInt._aux_1", boxed)] day_inst_hdiv_offset_int_aux_1,
    #[lean_obj::lean_export("Std.Time.Day.instHDivOffsetNat._aux_1", boxed)] day_inst_hdiv_offset_nat_aux_1,
    #[lean_obj::lean_export("Std.Time.Day.instHMulIntOffset._aux_1", boxed)] day_inst_hmul_int_offset_aux_1,
    #[lean_obj::lean_export("Std.Time.Day.instHMulNatOffset._aux_1", boxed)] day_inst_hmul_nat_offset_aux_1,
    #[lean_obj::lean_export("Std.Time.Day.instHMulOffsetInt._aux_1", boxed)] day_inst_hmul_offset_int_aux_1,
    #[lean_obj::lean_export("Std.Time.Day.instHMulOffsetNat._aux_1", boxed)] day_inst_hmul_offset_nat_aux_1;
    #[lean_obj::lean_export("Std.Time.Week.instHDivOffsetInt._aux_1", boxed)] week_inst_hdiv_offset_int_aux_1,
    #[lean_obj::lean_export("Std.Time.Week.instHDivOffsetNat._aux_1", boxed)] week_inst_hdiv_offset_nat_aux_1,
    #[lean_obj::lean_export("Std.Time.Week.instHMulIntOffset._aux_1", boxed)] week_inst_hmul_int_offset_aux_1,
    #[lean_obj::lean_export("Std.Time.Week.instHMulNatOffset._aux_1", boxed)] week_inst_hmul_nat_offset_aux_1,
    #[lean_obj::lean_export("Std.Time.Week.instHMulOffsetInt._aux_1", boxed)] week_inst_hmul_offset_int_aux_1,
    #[lean_obj::lean_export("Std.Time.Week.instHMulOffsetNat._aux_1", boxed)] week_inst_hmul_offset_nat_aux_1;
    #[lean_obj::lean_export("Std.Time.Hour.instHDivOffsetInt._aux_1", boxed)] hour_inst_hdiv_offset_int_aux_1,
    #[lean_obj::lean_export("Std.Time.Hour.instHDivOffsetNat._aux_1", boxed)] hour_inst_hdiv_offset_nat_aux_1,
    #[lean_obj::lean_export("Std.Time.Hour.instHMulIntOffset._aux_1", boxed)] hour_inst_hmul_int_offset_aux_1,
    #[lean_obj::lean_export("Std.Time.Hour.instHMulNatOffset._aux_1", boxed)] hour_inst_hmul_nat_offset_aux_1,
    #[lean_obj::lean_export("Std.Time.Hour.instHMulOffsetInt._aux_1", boxed)] hour_inst_hmul_offset_int_aux_1,
    #[lean_obj::lean_export("Std.Time.Hour.instHMulOffsetNat._aux_1", boxed)] hour_inst_hmul_offset_nat_aux_1;
    #[lean_obj::lean_export("Std.Time.Millisecond.instHDivOffsetInt._aux_1", boxed)] millisecond_inst_hdiv_offset_int_aux_1,
    #[lean_obj::lean_export("Std.Time.Millisecond.instHDivOffsetNat._aux_1", boxed)] millisecond_inst_hdiv_offset_nat_aux_1,
    #[lean_obj::lean_export("Std.Time.Millisecond.instHMulIntOffset._aux_1", boxed)] millisecond_inst_hmul_int_offset_aux_1,
    #[lean_obj::lean_export("Std.Time.Millisecond.instHMulNatOffset._aux_1", boxed)] millisecond_inst_hmul_nat_offset_aux_1,
    #[lean_obj::lean_export("Std.Time.Millisecond.instHMulOffsetInt._aux_1", boxed)] millisecond_inst_hmul_offset_int_aux_1,
    #[lean_obj::lean_export("Std.Time.Millisecond.instHMulOffsetNat._aux_1", boxed)] millisecond_inst_hmul_offset_nat_aux_1;
    #[lean_obj::lean_export("Std.Time.Minute.instHDivOffsetInt._aux_1", boxed)] minute_inst_hdiv_offset_int_aux_1,
    #[lean_obj::lean_export("Std.Time.Minute.instHDivOffsetNat._aux_1", boxed)] minute_inst_hdiv_offset_nat_aux_1,
    #[lean_obj::lean_export("Std.Time.Minute.instHMulIntOffset._aux_1", boxed)] minute_inst_hmul_int_offset_aux_1,
    #[lean_obj::lean_export("Std.Time.Minute.instHMulNatOffset._aux_1", boxed)] minute_inst_hmul_nat_offset_aux_1,
    #[lean_obj::lean_export("Std.Time.Minute.instHMulOffsetInt._aux_1", boxed)] minute_inst_hmul_offset_int_aux_1,
    #[lean_obj::lean_export("Std.Time.Minute.instHMulOffsetNat._aux_1", boxed)] minute_inst_hmul_offset_nat_aux_1;
    #[lean_obj::lean_export("Std.Time.Nanosecond.instHDivOffsetInt._aux_1", boxed)] nanosecond_inst_hdiv_offset_int_aux_1,
    #[lean_obj::lean_export("Std.Time.Nanosecond.instHDivOffsetNat._aux_1", boxed)] nanosecond_inst_hdiv_offset_nat_aux_1,
    #[lean_obj::lean_export("Std.Time.Nanosecond.instHMulIntOffset._aux_1", boxed)] nanosecond_inst_hmul_int_offset_aux_1,
    #[lean_obj::lean_export("Std.Time.Nanosecond.instHMulNatOffset._aux_1", boxed)] nanosecond_inst_hmul_nat_offset_aux_1,
    #[lean_obj::lean_export("Std.Time.Nanosecond.instHMulOffsetInt._aux_1", boxed)] nanosecond_inst_hmul_offset_int_aux_1,
    #[lean_obj::lean_export("Std.Time.Nanosecond.instHMulOffsetNat._aux_1", boxed)] nanosecond_inst_hmul_offset_nat_aux_1;
    #[lean_obj::lean_export("Std.Time.Second.instHDivOffsetInt._aux_1", boxed)] second_inst_hdiv_offset_int_aux_1,
    #[lean_obj::lean_export("Std.Time.Second.instHDivOffsetNat._aux_1", boxed)] second_inst_hdiv_offset_nat_aux_1,
    #[lean_obj::lean_export("Std.Time.Second.instHMulIntOffset._aux_1", boxed)] second_inst_hmul_int_offset_aux_1,
    #[lean_obj::lean_export("Std.Time.Second.instHMulNatOffset._aux_1", boxed)] second_inst_hmul_nat_offset_aux_1,
    #[lean_obj::lean_export("Std.Time.Second.instHMulOffsetInt._aux_1", boxed)] second_inst_hmul_offset_int_aux_1,
    #[lean_obj::lean_export("Std.Time.Second.instHMulOffsetNat._aux_1", boxed)] second_inst_hmul_offset_nat_aux_1;
}

/// v4.37's `instance : HDiv Duration Int Duration`'s `hDiv d i := Duration.ofNanoseconds
/// (d.toNanoseconds.tdiv i)` (Duration.lean).
#[lean_obj::lean_export("Std.Time.Duration.instHDivInt._lam_0", boxed)]
pub fn duration_inst_hdiv_int_lam_0(d: &Obj, i: &Obj) -> Obj {
    duration_of_nanos(duration_nanos(d).div(int(i)))
}

/// v4.37's `instance : HDiv Duration Nat Duration`'s `hDiv d n`, as above (the `Nat` owned).
#[lean_obj::lean_export("Std.Time.Duration.instHDivNat._lam_0", boxed)]
pub fn duration_inst_hdiv_nat_lam_0(d: &Obj, n: Obj) -> Obj {
    duration_of_nanos(duration_nanos(d).div(&Int::of_nat(Nat::cast_ref(&n))))
}

/// v4.37's `instance : HMul Nat Duration Duration`'s `hMul n d := Duration.ofNanoseconds
/// (d.toNanoseconds * n)` (Duration.lean; the `Nat` owned).
#[lean_obj::lean_export("Std.Time.Duration.instHMulNat._lam_0", boxed)]
pub fn duration_inst_hmul_nat_lam_0(n: Obj, d: &Obj) -> Obj {
    duration_of_nanos(duration_nanos(d).mul(&Int::of_nat(Nat::cast_ref(&n))))
}

/// v4.37's `instance : HMul Duration Nat Duration`'s `hMul d n`, as above.
#[lean_obj::lean_export("Std.Time.Duration.instHMulNat_1._lam_0", boxed)]
pub fn duration_inst_hmul_nat_1_lam_0(d: &Obj, n: Obj) -> Obj {
    duration_of_nanos(duration_nanos(d).mul(&Int::of_nat(Nat::cast_ref(&n))))
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj, s};
    lean_obj::import! {
        pap fn p_l_std_time_day_insthdivoffsetint_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Day_instHDivOffsetInt___aux__1___boxed" / 2;
        pap fn p_l_std_time_day_insthdivoffsetnat_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Day_instHDivOffsetNat___aux__1___boxed" / 2;
        pap fn p_l_std_time_day_insthmulintoffset_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Day_instHMulIntOffset___aux__1___boxed" / 2;
        pap fn p_l_std_time_day_insthmulnatoffset_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Day_instHMulNatOffset___aux__1___boxed" / 2;
        pap fn p_l_std_time_day_insthmuloffsetint_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Day_instHMulOffsetInt___aux__1___boxed" / 2;
        pap fn p_l_std_time_day_insthmuloffsetnat_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Day_instHMulOffsetNat___aux__1___boxed" / 2;
        pap fn p_l_std_time_week_insthdivoffsetint_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Week_instHDivOffsetInt___aux__1___boxed" / 2;
        pap fn p_l_std_time_week_insthdivoffsetnat_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Week_instHDivOffsetNat___aux__1___boxed" / 2;
        pap fn p_l_std_time_week_insthmulintoffset_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Week_instHMulIntOffset___aux__1___boxed" / 2;
        pap fn p_l_std_time_week_insthmulnatoffset_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Week_instHMulNatOffset___aux__1___boxed" / 2;
        pap fn p_l_std_time_week_insthmuloffsetint_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Week_instHMulOffsetInt___aux__1___boxed" / 2;
        pap fn p_l_std_time_week_insthmuloffsetnat_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Week_instHMulOffsetNat___aux__1___boxed" / 2;
        pap fn p_l_std_time_hour_insthdivoffsetint_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Hour_instHDivOffsetInt___aux__1___boxed" / 2;
        pap fn p_l_std_time_hour_insthdivoffsetnat_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Hour_instHDivOffsetNat___aux__1___boxed" / 2;
        pap fn p_l_std_time_hour_insthmulintoffset_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Hour_instHMulIntOffset___aux__1___boxed" / 2;
        pap fn p_l_std_time_hour_insthmulnatoffset_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Hour_instHMulNatOffset___aux__1___boxed" / 2;
        pap fn p_l_std_time_hour_insthmuloffsetint_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Hour_instHMulOffsetInt___aux__1___boxed" / 2;
        pap fn p_l_std_time_hour_insthmuloffsetnat_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Hour_instHMulOffsetNat___aux__1___boxed" / 2;
        pap fn p_l_std_time_millisecond_insthdivoffsetint_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Millisecond_instHDivOffsetInt___aux__1___boxed" / 2;
        pap fn p_l_std_time_millisecond_insthdivoffsetnat_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Millisecond_instHDivOffsetNat___aux__1___boxed" / 2;
        pap fn p_l_std_time_millisecond_insthmulintoffset_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Millisecond_instHMulIntOffset___aux__1___boxed" / 2;
        pap fn p_l_std_time_millisecond_insthmulnatoffset_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Millisecond_instHMulNatOffset___aux__1___boxed" / 2;
        pap fn p_l_std_time_millisecond_insthmuloffsetint_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Millisecond_instHMulOffsetInt___aux__1___boxed" / 2;
        pap fn p_l_std_time_millisecond_insthmuloffsetnat_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Millisecond_instHMulOffsetNat___aux__1___boxed" / 2;
        pap fn p_l_std_time_minute_insthdivoffsetint_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Minute_instHDivOffsetInt___aux__1___boxed" / 2;
        pap fn p_l_std_time_minute_insthdivoffsetnat_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Minute_instHDivOffsetNat___aux__1___boxed" / 2;
        pap fn p_l_std_time_minute_insthmulintoffset_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Minute_instHMulIntOffset___aux__1___boxed" / 2;
        pap fn p_l_std_time_minute_insthmulnatoffset_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Minute_instHMulNatOffset___aux__1___boxed" / 2;
        pap fn p_l_std_time_minute_insthmuloffsetint_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Minute_instHMulOffsetInt___aux__1___boxed" / 2;
        pap fn p_l_std_time_minute_insthmuloffsetnat_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Minute_instHMulOffsetNat___aux__1___boxed" / 2;
        pap fn p_l_std_time_nanosecond_insthdivoffsetint_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Nanosecond_instHDivOffsetInt___aux__1___boxed" / 2;
        pap fn p_l_std_time_nanosecond_insthdivoffsetnat_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Nanosecond_instHDivOffsetNat___aux__1___boxed" / 2;
        pap fn p_l_std_time_nanosecond_insthmulintoffset_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Nanosecond_instHMulIntOffset___aux__1___boxed" / 2;
        pap fn p_l_std_time_nanosecond_insthmulnatoffset_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Nanosecond_instHMulNatOffset___aux__1___boxed" / 2;
        pap fn p_l_std_time_nanosecond_insthmuloffsetint_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Nanosecond_instHMulOffsetInt___aux__1___boxed" / 2;
        pap fn p_l_std_time_nanosecond_insthmuloffsetnat_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Nanosecond_instHMulOffsetNat___aux__1___boxed" / 2;
        pap fn p_l_std_time_second_insthdivoffsetint_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Second_instHDivOffsetInt___aux__1___boxed" / 2;
        pap fn p_l_std_time_second_insthdivoffsetnat_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Second_instHDivOffsetNat___aux__1___boxed" / 2;
        pap fn p_l_std_time_second_insthmulintoffset_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Second_instHMulIntOffset___aux__1___boxed" / 2;
        pap fn p_l_std_time_second_insthmulnatoffset_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Second_instHMulNatOffset___aux__1___boxed" / 2;
        pap fn p_l_std_time_second_insthmuloffsetint_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Second_instHMulOffsetInt___aux__1___boxed" / 2;
        pap fn p_l_std_time_second_insthmuloffsetnat_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Second_instHMulOffsetNat___aux__1___boxed" / 2;
        pap fn p_l_std_time_duration_insthdivint_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Duration_instHDivInt___lam__0___boxed" / 2;
        pap fn p_l_std_time_duration_insthdivnat_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Duration_instHDivNat___lam__0___boxed" / 2;
        pap fn p_l_std_time_duration_insthmulnat_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Duration_instHMulNat___lam__0___boxed" / 2;
        pap fn p_l_std_time_duration_insthmulnat_1_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Duration_instHMulNat__1___lam__0___boxed" / 2;
        fn f_l_lean_mkatom(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_mkAtom";
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
        fn f_l_std_time_internal_instinhabitedunitval_default_redarg() -> lean_obj::Obj = "l_Std_Time_Internal_instInhabitedUnitVal_default___redArg";
        fn f_lean_int_add(a0: &lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "lean_int_add";
        fn f_lean_int_emod(a0: &lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "lean_int_emod";
        fn f_lean_int_sub(a0: &lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "lean_int_sub";
        fn f_lean_nat_to_int(a0: lean_obj::Obj) -> lean_obj::Obj = "lean_nat_to_int";
        pap fn p_l_int_add_boxed_0() -> lean_obj::closure::Closure = "l_Int_add___boxed" / 2;
        pap fn p_l_int_ediv_boxed_0() -> lean_obj::closure::Closure = "l_Int_ediv___boxed" / 2;
        pap fn p_l_int_mul_boxed_0() -> lean_obj::closure::Closure = "l_Int_mul___boxed" / 2;
        pap fn p_l_int_neg_boxed_0() -> lean_obj::closure::Closure = "l_Int_neg___boxed" / 1;
        pap fn p_l_int_repr_boxed_0() -> lean_obj::closure::Closure = "l_Int_repr___boxed" / 1;
        pap fn p_l_int_sub_boxed_0() -> lean_obj::closure::Closure = "l_Int_sub___boxed" / 2;
        pap fn p_l_std_time_day_insthdivoffsetint_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Day_instHDivOffsetInt___aux__1___boxed" / 2;
        pap fn p_l_std_time_day_insthdivoffsetnat_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Day_instHDivOffsetNat___aux__1___boxed" / 2;
        pap fn p_l_std_time_day_insthmulintoffset_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Day_instHMulIntOffset___aux__1___boxed" / 2;
        pap fn p_l_std_time_day_insthmulnatoffset_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Day_instHMulNatOffset___aux__1___boxed" / 2;
        pap fn p_l_std_time_day_insthmuloffsetint_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Day_instHMulOffsetInt___aux__1___boxed" / 2;
        pap fn p_l_std_time_day_insthmuloffsetnat_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Day_instHMulOffsetNat___aux__1___boxed" / 2;
        pap fn p_l_std_time_day_instordoffset_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Day_instOrdOffset___aux__1___boxed" / 2;
        pap fn p_l_std_time_day_instordordinal_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Day_instOrdOrdinal___aux__1___boxed" / 2;
        pap fn p_l_std_time_day_instreprordinal_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Day_instReprOrdinal___lam__0___boxed" / 2;
        pap fn p_l_std_time_hour_insthdivoffsetint_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Hour_instHDivOffsetInt___aux__1___boxed" / 2;
        pap fn p_l_std_time_hour_insthdivoffsetnat_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Hour_instHDivOffsetNat___aux__1___boxed" / 2;
        pap fn p_l_std_time_hour_insthmulintoffset_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Hour_instHMulIntOffset___aux__1___boxed" / 2;
        pap fn p_l_std_time_hour_insthmulnatoffset_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Hour_instHMulNatOffset___aux__1___boxed" / 2;
        pap fn p_l_std_time_hour_insthmuloffsetint_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Hour_instHMulOffsetInt___aux__1___boxed" / 2;
        pap fn p_l_std_time_hour_insthmuloffsetnat_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Hour_instHMulOffsetNat___aux__1___boxed" / 2;
        pap fn p_l_std_time_hour_instordoffset_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Hour_instOrdOffset___aux__1___boxed" / 2;
        pap fn p_l_std_time_hour_instordordinal_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Hour_instOrdOrdinal___aux__1___boxed" / 2;
        pap fn p_l_std_time_hour_instreprordinal_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Hour_instReprOrdinal___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthaddoffsetoffset_10_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHAddOffsetOffset__10___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthaddoffsetoffset_11_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHAddOffsetOffset__11___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthaddoffsetoffset_12_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHAddOffsetOffset__12___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthaddoffsetoffset_13_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHAddOffsetOffset__13___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthaddoffsetoffset_14_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHAddOffsetOffset__14___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthaddoffsetoffset_15_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHAddOffsetOffset__15___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthaddoffsetoffset_16_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHAddOffsetOffset__16___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthaddoffsetoffset_17_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHAddOffsetOffset__17___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthaddoffsetoffset_18_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHAddOffsetOffset__18___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthaddoffsetoffset_19_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHAddOffsetOffset__19___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthaddoffsetoffset_1_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHAddOffsetOffset__1___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthaddoffsetoffset_20_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHAddOffsetOffset__20___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthaddoffsetoffset_22_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHAddOffsetOffset__22___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthaddoffsetoffset_23_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHAddOffsetOffset__23___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthaddoffsetoffset_24_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHAddOffsetOffset__24___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthaddoffsetoffset_25_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHAddOffsetOffset__25___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthaddoffsetoffset_26_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHAddOffsetOffset__26___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthaddoffsetoffset_28_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHAddOffsetOffset__28___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthaddoffsetoffset_29_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHAddOffsetOffset__29___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthaddoffsetoffset_2_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHAddOffsetOffset__2___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthaddoffsetoffset_30_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHAddOffsetOffset__30___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthaddoffsetoffset_31_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHAddOffsetOffset__31___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthaddoffsetoffset_32_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHAddOffsetOffset__32___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthaddoffsetoffset_33_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHAddOffsetOffset__33___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthaddoffsetoffset_34_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHAddOffsetOffset__34___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthaddoffsetoffset_35_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHAddOffsetOffset__35___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthaddoffsetoffset_36_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHAddOffsetOffset__36___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthaddoffsetoffset_37_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHAddOffsetOffset__37___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthaddoffsetoffset_38_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHAddOffsetOffset__38___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthaddoffsetoffset_39_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHAddOffsetOffset__39___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthaddoffsetoffset_3_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHAddOffsetOffset__3___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthaddoffsetoffset_40_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHAddOffsetOffset__40___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthaddoffsetoffset_41_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHAddOffsetOffset__41___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthaddoffsetoffset_4_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHAddOffsetOffset__4___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthaddoffsetoffset_5_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHAddOffsetOffset__5___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthaddoffsetoffset_6_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHAddOffsetOffset__6___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthaddoffsetoffset_7_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHAddOffsetOffset__7___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthaddoffsetoffset_8_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHAddOffsetOffset__8___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthaddoffsetoffset_9_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHAddOffsetOffset__9___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthaddoffsetoffset_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHAddOffsetOffset___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthsuboffsetoffset_10_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHSubOffsetOffset__10___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthsuboffsetoffset_11_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHSubOffsetOffset__11___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthsuboffsetoffset_12_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHSubOffsetOffset__12___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthsuboffsetoffset_13_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHSubOffsetOffset__13___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthsuboffsetoffset_14_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHSubOffsetOffset__14___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthsuboffsetoffset_15_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHSubOffsetOffset__15___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthsuboffsetoffset_16_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHSubOffsetOffset__16___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthsuboffsetoffset_17_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHSubOffsetOffset__17___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthsuboffsetoffset_18_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHSubOffsetOffset__18___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthsuboffsetoffset_19_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHSubOffsetOffset__19___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthsuboffsetoffset_1_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHSubOffsetOffset__1___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthsuboffsetoffset_20_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHSubOffsetOffset__20___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthsuboffsetoffset_22_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHSubOffsetOffset__22___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthsuboffsetoffset_23_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHSubOffsetOffset__23___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthsuboffsetoffset_24_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHSubOffsetOffset__24___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthsuboffsetoffset_25_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHSubOffsetOffset__25___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthsuboffsetoffset_26_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHSubOffsetOffset__26___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthsuboffsetoffset_28_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHSubOffsetOffset__28___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthsuboffsetoffset_29_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHSubOffsetOffset__29___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthsuboffsetoffset_2_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHSubOffsetOffset__2___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthsuboffsetoffset_30_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHSubOffsetOffset__30___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthsuboffsetoffset_31_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHSubOffsetOffset__31___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthsuboffsetoffset_32_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHSubOffsetOffset__32___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthsuboffsetoffset_33_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHSubOffsetOffset__33___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthsuboffsetoffset_34_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHSubOffsetOffset__34___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthsuboffsetoffset_35_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHSubOffsetOffset__35___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthsuboffsetoffset_36_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHSubOffsetOffset__36___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthsuboffsetoffset_37_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHSubOffsetOffset__37___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthsuboffsetoffset_38_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHSubOffsetOffset__38___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthsuboffsetoffset_39_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHSubOffsetOffset__39___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthsuboffsetoffset_3_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHSubOffsetOffset__3___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthsuboffsetoffset_40_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHSubOffsetOffset__40___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthsuboffsetoffset_41_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHSubOffsetOffset__41___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthsuboffsetoffset_4_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHSubOffsetOffset__4___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthsuboffsetoffset_5_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHSubOffsetOffset__5___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthsuboffsetoffset_6_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHSubOffsetOffset__6___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthsuboffsetoffset_7_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHSubOffsetOffset__7___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthsuboffsetoffset_8_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHSubOffsetOffset__8___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthsuboffsetoffset_9_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHSubOffsetOffset__9___lam__0___boxed" / 2;
        pap fn p_l_std_time_insthsuboffsetoffset_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instHSubOffsetOffset___lam__0___boxed" / 2;
        pap fn p_l_std_time_instordhourmarker_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_instOrdHourMarker___lam__0___boxed" / 2;
        pap fn p_l_std_time_millisecond_insthdivoffsetint_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Millisecond_instHDivOffsetInt___aux__1___boxed" / 2;
        pap fn p_l_std_time_millisecond_insthdivoffsetnat_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Millisecond_instHDivOffsetNat___aux__1___boxed" / 2;
        pap fn p_l_std_time_millisecond_insthmulintoffset_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Millisecond_instHMulIntOffset___aux__1___boxed" / 2;
        pap fn p_l_std_time_millisecond_insthmulnatoffset_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Millisecond_instHMulNatOffset___aux__1___boxed" / 2;
        pap fn p_l_std_time_millisecond_insthmuloffsetint_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Millisecond_instHMulOffsetInt___aux__1___boxed" / 2;
        pap fn p_l_std_time_millisecond_insthmuloffsetnat_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Millisecond_instHMulOffsetNat___aux__1___boxed" / 2;
        pap fn p_l_std_time_millisecond_instordoffset_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Millisecond_instOrdOffset___aux__1___boxed" / 2;
        pap fn p_l_std_time_millisecond_instordordinal_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Millisecond_instOrdOrdinal___aux__1___boxed" / 2;
        pap fn p_l_std_time_millisecond_instreprordinal_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Millisecond_instReprOrdinal___lam__0___boxed" / 2;
        pap fn p_l_std_time_minute_insthdivoffsetint_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Minute_instHDivOffsetInt___aux__1___boxed" / 2;
        pap fn p_l_std_time_minute_insthdivoffsetnat_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Minute_instHDivOffsetNat___aux__1___boxed" / 2;
        pap fn p_l_std_time_minute_insthmulintoffset_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Minute_instHMulIntOffset___aux__1___boxed" / 2;
        pap fn p_l_std_time_minute_insthmulnatoffset_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Minute_instHMulNatOffset___aux__1___boxed" / 2;
        pap fn p_l_std_time_minute_insthmuloffsetint_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Minute_instHMulOffsetInt___aux__1___boxed" / 2;
        pap fn p_l_std_time_minute_insthmuloffsetnat_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Minute_instHMulOffsetNat___aux__1___boxed" / 2;
        pap fn p_l_std_time_minute_instordoffset_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Minute_instOrdOffset___aux__1___boxed" / 2;
        pap fn p_l_std_time_minute_instordordinal_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Minute_instOrdOrdinal___aux__1___boxed" / 2;
        pap fn p_l_std_time_minute_instreprordinal_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Minute_instReprOrdinal___lam__0___boxed" / 2;
        pap fn p_l_std_time_month_instordoffset_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Month_instOrdOffset___aux__1___boxed" / 2;
        pap fn p_l_std_time_month_instordordinal_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Month_instOrdOrdinal___aux__1___boxed" / 2;
        pap fn p_l_std_time_month_instordquarter_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Month_instOrdQuarter___aux__1___boxed" / 2;
        pap fn p_l_std_time_month_instreprordinal_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Month_instReprOrdinal___lam__0___boxed" / 2;
        pap fn p_l_std_time_nanosecond_insthdivoffsetint_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Nanosecond_instHDivOffsetInt___aux__1___boxed" / 2;
        pap fn p_l_std_time_nanosecond_insthdivoffsetnat_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Nanosecond_instHDivOffsetNat___aux__1___boxed" / 2;
        pap fn p_l_std_time_nanosecond_insthmulintoffset_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Nanosecond_instHMulIntOffset___aux__1___boxed" / 2;
        pap fn p_l_std_time_nanosecond_insthmulnatoffset_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Nanosecond_instHMulNatOffset___aux__1___boxed" / 2;
        pap fn p_l_std_time_nanosecond_insthmuloffsetint_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Nanosecond_instHMulOffsetInt___aux__1___boxed" / 2;
        pap fn p_l_std_time_nanosecond_insthmuloffsetnat_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Nanosecond_instHMulOffsetNat___aux__1___boxed" / 2;
        pap fn p_l_std_time_nanosecond_instordoffset_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Nanosecond_instOrdOffset___aux__1___boxed" / 2;
        pap fn p_l_std_time_nanosecond_instordordinal_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Nanosecond_instOrdOrdinal___aux__1___boxed" / 2;
        pap fn p_l_std_time_nanosecond_instordspan_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Nanosecond_instOrdSpan___aux__1___boxed" / 2;
        pap fn p_l_std_time_nanosecond_instreprordinal_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Nanosecond_instReprOrdinal___lam__0___boxed" / 2;
        pap fn p_l_std_time_nanosecond_ordinal_instordofday_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Nanosecond_Ordinal_instOrdOfDay___aux__1___boxed" / 2;
        pap fn p_l_std_time_second_insthdivoffsetint_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Second_instHDivOffsetInt___aux__1___boxed" / 2;
        pap fn p_l_std_time_second_insthdivoffsetnat_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Second_instHDivOffsetNat___aux__1___boxed" / 2;
        pap fn p_l_std_time_second_insthmulintoffset_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Second_instHMulIntOffset___aux__1___boxed" / 2;
        pap fn p_l_std_time_second_insthmulnatoffset_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Second_instHMulNatOffset___aux__1___boxed" / 2;
        pap fn p_l_std_time_second_insthmuloffsetint_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Second_instHMulOffsetInt___aux__1___boxed" / 2;
        pap fn p_l_std_time_second_insthmuloffsetnat_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Second_instHMulOffsetNat___aux__1___boxed" / 2;
        pap fn p_l_std_time_second_instordoffset_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Second_instOrdOffset___aux__1___boxed" / 2;
        pap fn p_l_std_time_second_instreproffset_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Second_instReprOffset___lam__0___boxed" / 2;
        pap fn p_l_std_time_week_aligned_instordordinal_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Week_Aligned_instOrdOrdinal___aux__1___boxed" / 2;
        pap fn p_l_std_time_week_insthdivoffsetint_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Week_instHDivOffsetInt___aux__1___boxed" / 2;
        pap fn p_l_std_time_week_insthdivoffsetnat_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Week_instHDivOffsetNat___aux__1___boxed" / 2;
        pap fn p_l_std_time_week_insthmulintoffset_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Week_instHMulIntOffset___aux__1___boxed" / 2;
        pap fn p_l_std_time_week_insthmulnatoffset_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Week_instHMulNatOffset___aux__1___boxed" / 2;
        pap fn p_l_std_time_week_insthmuloffsetint_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Week_instHMulOffsetInt___aux__1___boxed" / 2;
        pap fn p_l_std_time_week_insthmuloffsetnat_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Week_instHMulOffsetNat___aux__1___boxed" / 2;
        pap fn p_l_std_time_week_instordoffset_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Week_instOrdOffset___aux__1___boxed" / 2;
        pap fn p_l_std_time_week_instordordinal_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Week_instOrdOrdinal___aux__1___boxed" / 2;
        pap fn p_l_std_time_week_instreproffset_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Week_instReprOffset___lam__0___boxed" / 2;
        pap fn p_l_std_time_week_ofyear_instordordinal_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Week_OfYear_instOrdOrdinal___aux__1___boxed" / 2;
        pap fn p_l_std_time_year_instordoffset_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Year_instOrdOffset___aux__1___boxed" / 2;
        pap fn p_l_std_time_year_instreproffset_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Year_instReprOffset___lam__0___boxed" / 2;
        pap fn p_l_std_time_year_insttostringera_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Year_instToStringEra___lam__0___boxed" / 1;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Std.Time.Date.Unit.Month.0.Std.Time.Month.Ordinal.cumulativeSizes", module = "Std.Time.Date.Unit.Month")] pub c_l_private_std_time_date_unit_month_0_std_time_month_ordinal_cumulativesizes "_private.Std.Time.Date.Unit.Month.0.Std.Time.Month.Ordinal.cumulativeSizes" = {
        let v5468_x_1 = nat(334);
        let v5469_x_1 = f_lean_nat_to_int(v5468_x_1.clone());
        let v5477_x_1 = nat(304);
        let v5469_x_2 = f_lean_nat_to_int(v5477_x_1.clone());
        let v5476_x_1 = nat(273);
        let v5469_x_3 = f_lean_nat_to_int(v5476_x_1.clone());
        let v5475_x_1 = nat(243);
        let v5469_x_4 = f_lean_nat_to_int(v5475_x_1.clone());
        let v5474_x_1 = nat(212);
        let v5469_x_5 = f_lean_nat_to_int(v5474_x_1.clone());
        let v5473_x_1 = nat(181);
        let v5469_x_6 = f_lean_nat_to_int(v5473_x_1.clone());
        let v5472_x_1 = nat(151);
        let v5469_x_7 = f_lean_nat_to_int(v5472_x_1.clone());
        let v5471_x_1 = nat(120);
        let v5469_x_8 = f_lean_nat_to_int(v5471_x_1.clone());
        let v5470_x_1 = nat(90);
        let v5469_x_9 = f_lean_nat_to_int(v5470_x_1.clone());
        let v5467_x_1 = nat(59);
        let v5469_x_10 = f_lean_nat_to_int(v5467_x_1.clone());
        let v5469_x_11 = c_l_private_std_time_date_unit_month_0_std_time_month_ordinal_monthsizesnonleap_closed_2();
        let v5466_x_1 = nat(0);
        let v5469_x_12 = f_lean_nat_to_int(v5466_x_1.clone());
        let _x_13 = nat(12);
        let v5469_x_14 = obj(lean_obj::LArray::<lean_obj::Obj>::new());
        let v5469_x_15 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5469_x_14.clone()).push(v5469_x_12.clone()));
        let v5469_x_16 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5469_x_15.clone()).push(v5469_x_11.clone()));
        let v5469_x_17 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5469_x_16.clone()).push(v5469_x_10.clone()));
        let v5469_x_18 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5469_x_17.clone()).push(v5469_x_9.clone()));
        let v5469_x_19 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5469_x_18.clone()).push(v5469_x_8.clone()));
        let v5469_x_20 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5469_x_19.clone()).push(v5469_x_7.clone()));
        let v5469_x_21 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5469_x_20.clone()).push(v5469_x_6.clone()));
        let v5469_x_22 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5469_x_21.clone()).push(v5469_x_5.clone()));
        let v5469_x_23 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5469_x_22.clone()).push(v5469_x_4.clone()));
        let v5469_x_24 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5469_x_23.clone()).push(v5469_x_3.clone()));
        let v5469_x_25 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5469_x_24.clone()).push(v5469_x_2.clone()));
        obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5469_x_25.clone()).push(v5469_x_1.clone()))
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Std.Time.Date.Unit.Month.0.Std.Time.Month.Ordinal.monthSizesNonLeap", module = "Std.Time.Date.Unit.Month")] pub c_l_private_std_time_date_unit_month_0_std_time_month_ordinal_monthsizesnonleap "_private.Std.Time.Date.Unit.Month.0.Std.Time.Month.Ordinal.monthSizesNonLeap" = {
        let v5489_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_0();
        let v5488_x_1 = c_l_private_std_time_date_unit_month_0_std_time_month_ordinal_monthsizesnonleap_closed_4();
        let v5487_x_1 = c_l_private_std_time_date_unit_month_0_std_time_month_ordinal_monthsizesnonleap_closed_4();
        let v5486_x_1 = c_l_private_std_time_date_unit_month_0_std_time_month_ordinal_monthsizesnonleap_closed_4();
        let v5485_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_0();
        let v5485_x_2 = c_l_private_std_time_date_unit_month_0_std_time_month_ordinal_monthsizesnonleap_closed_0();
        let v5486_x_2 = f_lean_int_sub(&v5485_x_2, &v5485_x_1);
        let v5487_x_2 = f_lean_int_emod(&v5486_x_2, &v5486_x_1);
        let v5488_x_2 = f_lean_int_add(&v5487_x_2, &v5487_x_1);
        let v5489_x_2 = f_lean_int_emod(&v5488_x_2, &v5488_x_1);
        let v5490_x_1 = f_lean_int_add(&v5489_x_2, &v5489_x_1);
        let v5484_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_0();
        let v5483_x_1 = c_l_private_std_time_date_unit_month_0_std_time_month_ordinal_monthsizesnonleap_closed_4();
        let v5482_x_1 = c_l_private_std_time_date_unit_month_0_std_time_month_ordinal_monthsizesnonleap_closed_4();
        let v5481_x_1 = c_l_private_std_time_date_unit_month_0_std_time_month_ordinal_monthsizesnonleap_closed_4();
        let v5480_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_0();
        let v5479_x_1 = nat(28);
        let v5480_x_2 = f_lean_nat_to_int(v5479_x_1.clone());
        let v5481_x_2 = f_lean_int_sub(&v5480_x_2, &v5480_x_1);
        let v5482_x_2 = f_lean_int_emod(&v5481_x_2, &v5481_x_1);
        let v5483_x_2 = f_lean_int_add(&v5482_x_2, &v5482_x_1);
        let v5484_x_2 = f_lean_int_emod(&v5483_x_2, &v5483_x_1);
        let v5490_x_2 = f_lean_int_add(&v5484_x_2, &v5484_x_1);
        let v5496_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_0();
        let v5495_x_1 = c_l_private_std_time_date_unit_month_0_std_time_month_ordinal_monthsizesnonleap_closed_4();
        let v5494_x_1 = c_l_private_std_time_date_unit_month_0_std_time_month_ordinal_monthsizesnonleap_closed_4();
        let v5493_x_1 = c_l_private_std_time_date_unit_month_0_std_time_month_ordinal_monthsizesnonleap_closed_4();
        let v5492_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_0();
        let v5492_x_2 = c_l_private_std_time_date_unit_month_0_std_time_month_ordinal_monthsizesnonleap_closed_2();
        let v5493_x_2 = f_lean_int_sub(&v5492_x_2, &v5492_x_1);
        let v5494_x_2 = f_lean_int_emod(&v5493_x_2, &v5493_x_1);
        let v5495_x_2 = f_lean_int_add(&v5494_x_2, &v5494_x_1);
        let v5496_x_2 = f_lean_int_emod(&v5495_x_2, &v5495_x_1);
        let v5490_x_3 = f_lean_int_add(&v5496_x_2, &v5496_x_1);
        let _x_4 = nat(12);
        let v5490_x_5 = obj(lean_obj::LArray::<lean_obj::Obj>::new());
        let v5490_x_6 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5490_x_5.clone()).push(v5490_x_3.clone()));
        let v5490_x_7 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5490_x_6.clone()).push(v5490_x_2.clone()));
        let v5490_x_8 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5490_x_7.clone()).push(v5490_x_3.clone()));
        let v5490_x_9 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5490_x_8.clone()).push(v5490_x_1.clone()));
        let v5490_x_10 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5490_x_9.clone()).push(v5490_x_3.clone()));
        let v5490_x_11 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5490_x_10.clone()).push(v5490_x_1.clone()));
        let v5490_x_12 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5490_x_11.clone()).push(v5490_x_3.clone()));
        let v5490_x_13 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5490_x_12.clone()).push(v5490_x_3.clone()));
        let v5490_x_14 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5490_x_13.clone()).push(v5490_x_1.clone()));
        let v5490_x_15 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5490_x_14.clone()).push(v5490_x_3.clone()));
        let v5490_x_16 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5490_x_15.clone()).push(v5490_x_1.clone()));
        obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5490_x_16.clone()).push(v5490_x_3.clone()))
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_time_date_unit_month_0_std_time_month_ordinal_monthsizesnonleap_closed_0 "_private.Std.Time.Date.Unit.Month.0.Std.Time.Month.Ordinal.monthSizesNonLeap._closed_0" = {
        let x_1 = nat(30);
        f_lean_nat_to_int(x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_time_date_unit_month_0_std_time_month_ordinal_monthsizesnonleap_closed_2 "_private.Std.Time.Date.Unit.Month.0.Std.Time.Month.Ordinal.monthSizesNonLeap._closed_2" = {
        let x_1 = nat(31);
        f_lean_nat_to_int(x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_time_date_unit_month_0_std_time_month_ordinal_monthsizesnonleap_closed_4 "_private.Std.Time.Date.Unit.Month.0.Std.Time.Month.Ordinal.monthSizesNonLeap._closed_4" = {
        let x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_0();
        let v5491_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_0();
        let v5478_x_1 = c_l_private_std_time_date_unit_month_0_std_time_month_ordinal_monthsizesnonleap_closed_0();
        let v5478_x_2 = c_l_std_time_month_instofnatordinal_aux_1_closed_0();
        let v5491_x_2 = f_lean_int_add(&v5478_x_2, &v5478_x_1);
        let x_2 = f_lean_int_sub(&v5491_x_2, &v5491_x_1);
        f_lean_int_add(&x_2, &x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Day.instAddOffset", module = "Std.Time.Date.Unit.Day")] pub c_l_std_time_day_instaddoffset "Std.Time.Day.instAddOffset" = { obj(p_l_int_add_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Day.instHDivOffsetInt", module = "Std.Time.Date.Unit.Day")] pub c_l_std_time_day_insthdivoffsetint "Std.Time.Day.instHDivOffsetInt" = { obj(p_l_std_time_day_insthdivoffsetint_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Day.instHDivOffsetNat", module = "Std.Time.Date.Unit.Day")] pub c_l_std_time_day_insthdivoffsetnat "Std.Time.Day.instHDivOffsetNat" = { obj(p_l_std_time_day_insthdivoffsetnat_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Day.instHMulIntOffset", module = "Std.Time.Date.Unit.Day")] pub c_l_std_time_day_insthmulintoffset "Std.Time.Day.instHMulIntOffset" = { obj(p_l_std_time_day_insthmulintoffset_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Day.instHMulNatOffset", module = "Std.Time.Date.Unit.Day")] pub c_l_std_time_day_insthmulnatoffset "Std.Time.Day.instHMulNatOffset" = { obj(p_l_std_time_day_insthmulnatoffset_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Day.instHMulOffsetInt", module = "Std.Time.Date.Unit.Day")] pub c_l_std_time_day_insthmuloffsetint "Std.Time.Day.instHMulOffsetInt" = { obj(p_l_std_time_day_insthmuloffsetint_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Day.instHMulOffsetNat", module = "Std.Time.Date.Unit.Day")] pub c_l_std_time_day_insthmuloffsetnat "Std.Time.Day.instHMulOffsetNat" = { obj(p_l_std_time_day_insthmuloffsetnat_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Day.instInhabitedOffset", module = "Std.Time.Date.Unit.Day")] pub c_l_std_time_day_instinhabitedoffset "Std.Time.Day.instInhabitedOffset" = { c_l_std_time_day_instinhabitedoffset_aux_1_closed_0() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Day.instInhabitedOffset._aux_1", module = "Std.Time.Date.Unit.Day")] pub c_l_std_time_day_instinhabitedoffset_aux_1 "Std.Time.Day.instInhabitedOffset._aux_1" = { c_l_std_time_day_instinhabitedoffset_aux_1_closed_0() } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_day_instinhabitedoffset_aux_1_closed_0 "Std.Time.Day.instInhabitedOffset._aux_1._closed_0" = { f_l_std_time_internal_instinhabitedunitval_default_redarg() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Day.instInhabitedOrdinal", module = "Std.Time.Date.Unit.Day")] pub c_l_std_time_day_instinhabitedordinal "Std.Time.Day.instInhabitedOrdinal" = {
        let v7127_x_1 = c_l_std_time_day_instofnatordinal_aux_1_closed_0();
        let v7126_x_1 = c_l_std_time_day_instofnatordinal_aux_1_closed_4();
        let v7125_x_1 = c_l_std_time_day_instofnatordinal_aux_1_closed_4();
        let v7124_x_1 = c_l_std_time_day_instofnatordinal_aux_1_closed_4();
        let v7123_x_1 = c_l_std_time_day_instofnatordinal_aux_1_closed_0();
        let v7124_x_2 = f_lean_int_sub(&v7123_x_1, &v7123_x_1);
        let v7125_x_2 = f_lean_int_emod(&v7124_x_2, &v7124_x_1);
        let v7126_x_2 = f_lean_int_add(&v7125_x_2, &v7125_x_1);
        let v7127_x_2 = f_lean_int_emod(&v7126_x_2, &v7126_x_1);
        f_lean_int_add(&v7127_x_2, &v7127_x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Day.instLEOffset", module = "Std.Time.Date.Unit.Day")] pub c_l_std_time_day_instleoffset "Std.Time.Day.instLEOffset" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Day.instLEOrdinal", module = "Std.Time.Date.Unit.Day")] pub c_l_std_time_day_instleordinal "Std.Time.Day.instLEOrdinal" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Day.instLTOffset", module = "Std.Time.Date.Unit.Day")] pub c_l_std_time_day_instltoffset "Std.Time.Day.instLTOffset" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Day.instLTOrdinal", module = "Std.Time.Date.Unit.Day")] pub c_l_std_time_day_instltordinal "Std.Time.Day.instLTOrdinal" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Day.instNegOffset", module = "Std.Time.Date.Unit.Day")] pub c_l_std_time_day_instnegoffset "Std.Time.Day.instNegOffset" = { obj(p_l_int_neg_boxed_0()) } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_day_instofnatordinal_aux_1_closed_0 "Std.Time.Day.instOfNatOrdinal._aux_1._closed_0" = { let x_1 = nat(1); f_lean_nat_to_int(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_day_instofnatordinal_aux_1_closed_4 "Std.Time.Day.instOfNatOrdinal._aux_1._closed_4" = {
        let x_1 = c_l_std_time_day_instofnatordinal_aux_1_closed_0();
        let v7131_x_1 = c_l_std_time_day_instofnatordinal_aux_1_closed_0();
        let v7129_x_1 = nat(30);
        let v7130_x_1 = f_lean_nat_to_int(v7129_x_1.clone());
        let v7130_x_2 = c_l_std_time_day_instofnatordinal_aux_1_closed_0();
        let v7131_x_2 = f_lean_int_add(&v7130_x_2, &v7130_x_1);
        let x_2 = f_lean_int_sub(&v7131_x_2, &v7131_x_1);
        f_lean_int_add(&x_2, &x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Day.instOrdOffset", module = "Std.Time.Date.Unit.Day")] pub c_l_std_time_day_instordoffset "Std.Time.Day.instOrdOffset" = { obj(p_l_std_time_day_instordoffset_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Day.instOrdOrdinal", module = "Std.Time.Date.Unit.Day")] pub c_l_std_time_day_instordordinal "Std.Time.Day.instOrdOrdinal" = { obj(p_l_std_time_day_instordordinal_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Day.instReprOffset", module = "Std.Time.Date.Unit.Day")] pub c_l_std_time_day_instreproffset "Std.Time.Day.instReprOffset" = { c_l_std_time_day_instreprordinal_closed_0() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Day.instReprOrdinal", module = "Std.Time.Date.Unit.Day")] pub c_l_std_time_day_instreprordinal "Std.Time.Day.instReprOrdinal" = { c_l_std_time_day_instreprordinal_closed_0() } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_day_instreprordinal_closed_0 "Std.Time.Day.instReprOrdinal._closed_0" = { obj(p_l_std_time_day_instreprordinal_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Day.instSubOffset", module = "Std.Time.Date.Unit.Day")] pub c_l_std_time_day_instsuboffset "Std.Time.Day.instSubOffset" = { obj(p_l_int_sub_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Day.instToStringOffset", module = "Std.Time.Date.Unit.Day")] pub c_l_std_time_day_insttostringoffset "Std.Time.Day.instToStringOffset" = { obj(p_l_int_repr_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Day.Ordinal.ofNat._auto_1", module = "Std.Time.Date.Unit.Day")] pub c_l_std_time_day_ordinal_ofnat_auto_1 "Std.Time.Day.Ordinal.ofNat._auto_1" = { c_l_std_time_day_ordinal_ofyear_ofnat_auto_3_closed_26() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Day.Ordinal.OfYear.ofNat._auto_3", module = "Std.Time.Date.Unit.Day")] pub c_l_std_time_day_ordinal_ofyear_ofnat_auto_3 "Std.Time.Day.Ordinal.OfYear.ofNat._auto_3" = { c_l_std_time_day_ordinal_ofyear_ofnat_auto_3_closed_26() } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_day_ordinal_ofyear_ofnat_auto_3_closed_0 "Std.Time.Day.Ordinal.OfYear.ofNat._auto_3._closed_0" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_day_ordinal_ofyear_ofnat_auto_3_closed_1 "Std.Time.Day.Ordinal.OfYear.ofNat._auto_3._closed_1" = { s("Parser") } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_day_ordinal_ofyear_ofnat_auto_3_closed_10 "Std.Time.Day.Ordinal.OfYear.ofNat._auto_3._closed_10" = { s("decide") } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_day_ordinal_ofyear_ofnat_auto_3_closed_2 "Std.Time.Day.Ordinal.OfYear.ofNat._auto_3._closed_2" = { s("Tactic") } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_day_ordinal_ofyear_ofnat_auto_3_closed_26 "Std.Time.Day.Ordinal.OfYear.ofNat._auto_3._closed_26" = {
        let v7141_x_1 = c_l_std_time_day_ordinal_ofyear_ofnat_auto_3_closed_5();
        let v7141_x_2 = c_l_std_time_day_ordinal_ofyear_ofnat_auto_3_closed_9();
        let v7141_x_3 = boxed(2);
        let v7142_x_1 = ctor(1, [v7141_x_3.clone(), v7141_x_2.clone(), v7141_x_1.clone()], 0).finish();
        let v7142_x_2 = c_l_std_time_day_ordinal_ofyear_ofnat_auto_3_closed_5();
        let v7143_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v7142_x_2.clone()).push(v7142_x_1.clone()));
        let v7140_x_1 = s("optConfig");
        let v7140_x_2 = c_l_std_time_day_ordinal_ofyear_ofnat_auto_3_closed_2();
        let v7140_x_3 = c_l_std_time_day_ordinal_ofyear_ofnat_auto_3_closed_1();
        let v7140_x_4 = c_l_std_time_day_ordinal_ofyear_ofnat_auto_3_closed_0();
        let v7143_x_2 = f_l_lean_name_mkstr4(v7140_x_4.clone(), v7140_x_3.clone(), v7140_x_2.clone(), v7140_x_1.clone());
        let v7143_x_3 = boxed(2);
        let v7144_x_1 = ctor(1, [v7143_x_3.clone(), v7143_x_2.clone(), v7143_x_1.clone()], 0).finish();
        let v7137_x_1 = c_l_std_time_day_ordinal_ofyear_ofnat_auto_3_closed_10();
        let v7138_x_1 = f_l_lean_mkatom(v7137_x_1.clone());
        let v7138_x_2 = c_l_std_time_day_ordinal_ofyear_ofnat_auto_3_closed_5();
        let v7144_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v7138_x_2.clone()).push(v7138_x_1.clone()));
        let v7145_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v7144_x_2.clone()).push(v7144_x_1.clone()));
        let v7136_x_1 = c_l_std_time_day_ordinal_ofyear_ofnat_auto_3_closed_10();
        let v7136_x_2 = c_l_std_time_day_ordinal_ofyear_ofnat_auto_3_closed_2();
        let v7136_x_3 = c_l_std_time_day_ordinal_ofyear_ofnat_auto_3_closed_1();
        let v7136_x_4 = c_l_std_time_day_ordinal_ofyear_ofnat_auto_3_closed_0();
        let v7145_x_2 = f_l_lean_name_mkstr4(v7136_x_4.clone(), v7136_x_3.clone(), v7136_x_2.clone(), v7136_x_1.clone());
        let v7145_x_3 = boxed(2);
        let v7146_x_1 = ctor(1, [v7145_x_3.clone(), v7145_x_2.clone(), v7145_x_1.clone()], 0).finish();
        let v7146_x_2 = c_l_std_time_day_ordinal_ofyear_ofnat_auto_3_closed_5();
        let v7147_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v7146_x_2.clone()).push(v7146_x_1.clone()));
        let v7147_x_2 = c_l_std_time_day_ordinal_ofyear_ofnat_auto_3_closed_9();
        let v7147_x_3 = boxed(2);
        let v7148_x_1 = ctor(1, [v7147_x_3.clone(), v7147_x_2.clone(), v7147_x_1.clone()], 0).finish();
        let v7148_x_2 = c_l_std_time_day_ordinal_ofyear_ofnat_auto_3_closed_5();
        let v7149_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v7148_x_2.clone()).push(v7148_x_1.clone()));
        let v7154_x_1 = s("tacticSeq1Indented");
        let v7154_x_2 = c_l_std_time_day_ordinal_ofyear_ofnat_auto_3_closed_2();
        let v7154_x_3 = c_l_std_time_day_ordinal_ofyear_ofnat_auto_3_closed_1();
        let v7154_x_4 = c_l_std_time_day_ordinal_ofyear_ofnat_auto_3_closed_0();
        let v7149_x_2 = f_l_lean_name_mkstr4(v7154_x_4.clone(), v7154_x_3.clone(), v7154_x_2.clone(), v7154_x_1.clone());
        let v7149_x_3 = boxed(2);
        let v7150_x_1 = ctor(1, [v7149_x_3.clone(), v7149_x_2.clone(), v7149_x_1.clone()], 0).finish();
        let v7150_x_2 = c_l_std_time_day_ordinal_ofyear_ofnat_auto_3_closed_5();
        let x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v7150_x_2.clone()).push(v7150_x_1.clone()));
        let v7152_x_1 = s("tacticSeq");
        let v7152_x_2 = c_l_std_time_day_ordinal_ofyear_ofnat_auto_3_closed_2();
        let v7152_x_3 = c_l_std_time_day_ordinal_ofyear_ofnat_auto_3_closed_1();
        let v7152_x_4 = c_l_std_time_day_ordinal_ofyear_ofnat_auto_3_closed_0();
        let x_2 = f_l_lean_name_mkstr4(v7152_x_4.clone(), v7152_x_3.clone(), v7152_x_2.clone(), v7152_x_1.clone());
        let x_3 = boxed(2);
        ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_day_ordinal_ofyear_ofnat_auto_3_closed_5 "Std.Time.Day.Ordinal.OfYear.ofNat._auto_3._closed_5" = { let _x_1 = nat(0); obj(lean_obj::LArray::<lean_obj::Obj>::new()) } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_day_ordinal_ofyear_ofnat_auto_3_closed_9 "Std.Time.Day.Ordinal.OfYear.ofNat._auto_3._closed_9" = { let x_1 = s("null"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Hour.instAddOffset", module = "Std.Time.Time.Unit.Hour")] pub c_l_std_time_hour_instaddoffset "Std.Time.Hour.instAddOffset" = { obj(p_l_int_add_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Hour.instHDivOffsetInt", module = "Std.Time.Time.Unit.Hour")] pub c_l_std_time_hour_insthdivoffsetint "Std.Time.Hour.instHDivOffsetInt" = { obj(p_l_std_time_hour_insthdivoffsetint_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Hour.instHDivOffsetNat", module = "Std.Time.Time.Unit.Hour")] pub c_l_std_time_hour_insthdivoffsetnat "Std.Time.Hour.instHDivOffsetNat" = { obj(p_l_std_time_hour_insthdivoffsetnat_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Hour.instHMulIntOffset", module = "Std.Time.Time.Unit.Hour")] pub c_l_std_time_hour_insthmulintoffset "Std.Time.Hour.instHMulIntOffset" = { obj(p_l_std_time_hour_insthmulintoffset_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Hour.instHMulNatOffset", module = "Std.Time.Time.Unit.Hour")] pub c_l_std_time_hour_insthmulnatoffset "Std.Time.Hour.instHMulNatOffset" = { obj(p_l_std_time_hour_insthmulnatoffset_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Hour.instHMulOffsetInt", module = "Std.Time.Time.Unit.Hour")] pub c_l_std_time_hour_insthmuloffsetint "Std.Time.Hour.instHMulOffsetInt" = { obj(p_l_std_time_hour_insthmuloffsetint_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Hour.instHMulOffsetNat", module = "Std.Time.Time.Unit.Hour")] pub c_l_std_time_hour_insthmuloffsetnat "Std.Time.Hour.instHMulOffsetNat" = { obj(p_l_std_time_hour_insthmuloffsetnat_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Hour.instInhabitedOffset", module = "Std.Time.Time.Unit.Hour")] pub c_l_std_time_hour_instinhabitedoffset "Std.Time.Hour.instInhabitedOffset" = { c_l_std_time_hour_instinhabitedoffset_aux_1_closed_0() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Hour.instInhabitedOffset._aux_1", module = "Std.Time.Time.Unit.Hour")] pub c_l_std_time_hour_instinhabitedoffset_aux_1 "Std.Time.Hour.instInhabitedOffset._aux_1" = { c_l_std_time_hour_instinhabitedoffset_aux_1_closed_0() } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_hour_instinhabitedoffset_aux_1_closed_0 "Std.Time.Hour.instInhabitedOffset._aux_1._closed_0" = { f_l_std_time_internal_instinhabitedunitval_default_redarg() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Hour.instInhabitedOrdinal", module = "Std.Time.Time.Unit.Hour")] pub c_l_std_time_hour_instinhabitedordinal "Std.Time.Hour.instInhabitedOrdinal" = {
        let v7421_x_1 = c_l_std_time_hour_instreprordinal_aux_1_closed_0();
        let v7420_x_1 = c_l_std_time_hour_instofnatordinal_aux_1_closed_4();
        let v7419_x_1 = c_l_std_time_hour_instofnatordinal_aux_1_closed_4();
        let v7418_x_1 = c_l_std_time_hour_instofnatordinal_aux_1_closed_4();
        let v7417_x_1 = c_l_std_time_hour_instreprordinal_aux_1_closed_0();
        let v7418_x_2 = f_lean_int_sub(&v7417_x_1, &v7417_x_1);
        let v7419_x_2 = f_lean_int_emod(&v7418_x_2, &v7418_x_1);
        let v7420_x_2 = f_lean_int_add(&v7419_x_2, &v7419_x_1);
        let v7421_x_2 = f_lean_int_emod(&v7420_x_2, &v7420_x_1);
        f_lean_int_add(&v7421_x_2, &v7421_x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Hour.instLEOffset", module = "Std.Time.Time.Unit.Hour")] pub c_l_std_time_hour_instleoffset "Std.Time.Hour.instLEOffset" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Hour.instLEOrdinal", module = "Std.Time.Time.Unit.Hour")] pub c_l_std_time_hour_instleordinal "Std.Time.Hour.instLEOrdinal" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Hour.instLTOffset", module = "Std.Time.Time.Unit.Hour")] pub c_l_std_time_hour_instltoffset "Std.Time.Hour.instLTOffset" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Hour.instLTOrdinal", module = "Std.Time.Time.Unit.Hour")] pub c_l_std_time_hour_instltordinal "Std.Time.Hour.instLTOrdinal" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Hour.instNegOffset", module = "Std.Time.Time.Unit.Hour")] pub c_l_std_time_hour_instnegoffset "Std.Time.Hour.instNegOffset" = { obj(p_l_int_neg_boxed_0()) } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_hour_instofnatordinal_aux_1_closed_4 "Std.Time.Hour.instOfNatOrdinal._aux_1._closed_4" = {
        let v7426_x_1 = nat(1);
        let x_1 = f_lean_nat_to_int(v7426_x_1.clone());
        let v7425_x_1 = c_l_std_time_hour_instreprordinal_aux_1_closed_0();
        let v7423_x_1 = nat(23);
        let v7424_x_1 = f_lean_nat_to_int(v7423_x_1.clone());
        let v7424_x_2 = c_l_std_time_hour_instreprordinal_aux_1_closed_0();
        let v7425_x_2 = f_lean_int_add(&v7424_x_2, &v7424_x_1);
        let x_2 = f_lean_int_sub(&v7425_x_2, &v7425_x_1);
        f_lean_int_add(&x_2, &x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Hour.instOrdOffset", module = "Std.Time.Time.Unit.Hour")] pub c_l_std_time_hour_instordoffset "Std.Time.Hour.instOrdOffset" = { obj(p_l_std_time_hour_instordoffset_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Hour.instOrdOrdinal", module = "Std.Time.Time.Unit.Hour")] pub c_l_std_time_hour_instordordinal "Std.Time.Hour.instOrdOrdinal" = { obj(p_l_std_time_hour_instordordinal_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Hour.instReprOffset", module = "Std.Time.Time.Unit.Hour")] pub c_l_std_time_hour_instreproffset "Std.Time.Hour.instReprOffset" = { c_l_std_time_hour_instreprordinal_closed_0() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Hour.instReprOrdinal", module = "Std.Time.Time.Unit.Hour")] pub c_l_std_time_hour_instreprordinal "Std.Time.Hour.instReprOrdinal" = { c_l_std_time_hour_instreprordinal_closed_0() } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_hour_instreprordinal_aux_1_closed_0 "Std.Time.Hour.instReprOrdinal._aux_1._closed_0" = { let x_1 = nat(0); f_lean_nat_to_int(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_hour_instreprordinal_closed_0 "Std.Time.Hour.instReprOrdinal._closed_0" = { obj(p_l_std_time_hour_instreprordinal_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Hour.instSubOffset", module = "Std.Time.Time.Unit.Hour")] pub c_l_std_time_hour_instsuboffset "Std.Time.Hour.instSubOffset" = { obj(p_l_int_sub_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Hour.instToStringOffset", module = "Std.Time.Time.Unit.Hour")] pub c_l_std_time_hour_insttostringoffset "Std.Time.Hour.instToStringOffset" = { obj(p_l_int_repr_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthaddoffsetoffset "Std.Time.instHAddOffsetOffset" = { obj(p_l_std_time_insthaddoffsetoffset_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_1", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthaddoffsetoffset_1 "Std.Time.instHAddOffsetOffset_1" = { obj(p_l_std_time_insthaddoffsetoffset_1_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_10", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthaddoffsetoffset_10 "Std.Time.instHAddOffsetOffset_10" = { obj(p_l_std_time_insthaddoffsetoffset_10_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_11", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthaddoffsetoffset_11 "Std.Time.instHAddOffsetOffset_11" = { obj(p_l_std_time_insthaddoffsetoffset_11_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_12", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthaddoffsetoffset_12 "Std.Time.instHAddOffsetOffset_12" = { obj(p_l_std_time_insthaddoffsetoffset_12_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_13", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthaddoffsetoffset_13 "Std.Time.instHAddOffsetOffset_13" = { obj(p_l_std_time_insthaddoffsetoffset_13_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_14", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthaddoffsetoffset_14 "Std.Time.instHAddOffsetOffset_14" = { c_l_std_time_insthaddoffsetoffset_14_closed_0() } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_insthaddoffsetoffset_14_closed_0 "Std.Time.instHAddOffsetOffset_14._closed_0" = { obj(p_l_std_time_insthaddoffsetoffset_14_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_15", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthaddoffsetoffset_15 "Std.Time.instHAddOffsetOffset_15" = { obj(p_l_std_time_insthaddoffsetoffset_15_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_16", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthaddoffsetoffset_16 "Std.Time.instHAddOffsetOffset_16" = { obj(p_l_std_time_insthaddoffsetoffset_16_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_17", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthaddoffsetoffset_17 "Std.Time.instHAddOffsetOffset_17" = { obj(p_l_std_time_insthaddoffsetoffset_17_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_18", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthaddoffsetoffset_18 "Std.Time.instHAddOffsetOffset_18" = { obj(p_l_std_time_insthaddoffsetoffset_18_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_19", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthaddoffsetoffset_19 "Std.Time.instHAddOffsetOffset_19" = { obj(p_l_std_time_insthaddoffsetoffset_19_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_2", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthaddoffsetoffset_2 "Std.Time.instHAddOffsetOffset_2" = { obj(p_l_std_time_insthaddoffsetoffset_2_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_20", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthaddoffsetoffset_20 "Std.Time.instHAddOffsetOffset_20" = { c_l_std_time_insthaddoffsetoffset_20_closed_0() } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_insthaddoffsetoffset_20_closed_0 "Std.Time.instHAddOffsetOffset_20._closed_0" = { obj(p_l_std_time_insthaddoffsetoffset_20_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_21", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthaddoffsetoffset_21 "Std.Time.instHAddOffsetOffset_21" = { c_l_std_time_insthaddoffsetoffset_14_closed_0() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_22", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthaddoffsetoffset_22 "Std.Time.instHAddOffsetOffset_22" = { obj(p_l_std_time_insthaddoffsetoffset_22_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_23", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthaddoffsetoffset_23 "Std.Time.instHAddOffsetOffset_23" = { obj(p_l_std_time_insthaddoffsetoffset_23_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_24", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthaddoffsetoffset_24 "Std.Time.instHAddOffsetOffset_24" = { obj(p_l_std_time_insthaddoffsetoffset_24_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_25", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthaddoffsetoffset_25 "Std.Time.instHAddOffsetOffset_25" = { obj(p_l_std_time_insthaddoffsetoffset_25_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_26", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthaddoffsetoffset_26 "Std.Time.instHAddOffsetOffset_26" = { obj(p_l_std_time_insthaddoffsetoffset_26_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_27", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthaddoffsetoffset_27 "Std.Time.instHAddOffsetOffset_27" = { c_l_std_time_insthaddoffsetoffset_20_closed_0() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_28", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthaddoffsetoffset_28 "Std.Time.instHAddOffsetOffset_28" = { obj(p_l_std_time_insthaddoffsetoffset_28_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_29", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthaddoffsetoffset_29 "Std.Time.instHAddOffsetOffset_29" = { obj(p_l_std_time_insthaddoffsetoffset_29_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_3", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthaddoffsetoffset_3 "Std.Time.instHAddOffsetOffset_3" = { obj(p_l_std_time_insthaddoffsetoffset_3_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_30", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthaddoffsetoffset_30 "Std.Time.instHAddOffsetOffset_30" = { obj(p_l_std_time_insthaddoffsetoffset_30_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_31", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthaddoffsetoffset_31 "Std.Time.instHAddOffsetOffset_31" = { obj(p_l_std_time_insthaddoffsetoffset_31_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_32", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthaddoffsetoffset_32 "Std.Time.instHAddOffsetOffset_32" = { obj(p_l_std_time_insthaddoffsetoffset_32_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_33", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthaddoffsetoffset_33 "Std.Time.instHAddOffsetOffset_33" = { obj(p_l_std_time_insthaddoffsetoffset_33_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_34", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthaddoffsetoffset_34 "Std.Time.instHAddOffsetOffset_34" = { obj(p_l_std_time_insthaddoffsetoffset_34_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_35", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthaddoffsetoffset_35 "Std.Time.instHAddOffsetOffset_35" = { obj(p_l_std_time_insthaddoffsetoffset_35_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_36", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthaddoffsetoffset_36 "Std.Time.instHAddOffsetOffset_36" = { obj(p_l_std_time_insthaddoffsetoffset_36_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_37", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthaddoffsetoffset_37 "Std.Time.instHAddOffsetOffset_37" = { obj(p_l_std_time_insthaddoffsetoffset_37_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_38", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthaddoffsetoffset_38 "Std.Time.instHAddOffsetOffset_38" = { obj(p_l_std_time_insthaddoffsetoffset_38_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_39", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthaddoffsetoffset_39 "Std.Time.instHAddOffsetOffset_39" = { obj(p_l_std_time_insthaddoffsetoffset_39_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_4", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthaddoffsetoffset_4 "Std.Time.instHAddOffsetOffset_4" = { obj(p_l_std_time_insthaddoffsetoffset_4_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_40", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthaddoffsetoffset_40 "Std.Time.instHAddOffsetOffset_40" = { obj(p_l_std_time_insthaddoffsetoffset_40_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_41", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthaddoffsetoffset_41 "Std.Time.instHAddOffsetOffset_41" = { obj(p_l_std_time_insthaddoffsetoffset_41_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_5", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthaddoffsetoffset_5 "Std.Time.instHAddOffsetOffset_5" = { obj(p_l_std_time_insthaddoffsetoffset_5_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_6", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthaddoffsetoffset_6 "Std.Time.instHAddOffsetOffset_6" = { obj(p_l_std_time_insthaddoffsetoffset_6_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_7", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthaddoffsetoffset_7 "Std.Time.instHAddOffsetOffset_7" = { obj(p_l_std_time_insthaddoffsetoffset_7_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_8", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthaddoffsetoffset_8 "Std.Time.instHAddOffsetOffset_8" = { obj(p_l_std_time_insthaddoffsetoffset_8_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHAddOffsetOffset_9", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthaddoffsetoffset_9 "Std.Time.instHAddOffsetOffset_9" = { obj(p_l_std_time_insthaddoffsetoffset_9_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthsuboffsetoffset "Std.Time.instHSubOffsetOffset" = { obj(p_l_std_time_insthsuboffsetoffset_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_1", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthsuboffsetoffset_1 "Std.Time.instHSubOffsetOffset_1" = { obj(p_l_std_time_insthsuboffsetoffset_1_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_10", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthsuboffsetoffset_10 "Std.Time.instHSubOffsetOffset_10" = { obj(p_l_std_time_insthsuboffsetoffset_10_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_11", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthsuboffsetoffset_11 "Std.Time.instHSubOffsetOffset_11" = { obj(p_l_std_time_insthsuboffsetoffset_11_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_12", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthsuboffsetoffset_12 "Std.Time.instHSubOffsetOffset_12" = { obj(p_l_std_time_insthsuboffsetoffset_12_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_13", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthsuboffsetoffset_13 "Std.Time.instHSubOffsetOffset_13" = { obj(p_l_std_time_insthsuboffsetoffset_13_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_14", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthsuboffsetoffset_14 "Std.Time.instHSubOffsetOffset_14" = { c_l_std_time_insthsuboffsetoffset_14_closed_0() } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_insthsuboffsetoffset_14_closed_0 "Std.Time.instHSubOffsetOffset_14._closed_0" = { obj(p_l_std_time_insthsuboffsetoffset_14_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_15", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthsuboffsetoffset_15 "Std.Time.instHSubOffsetOffset_15" = { obj(p_l_std_time_insthsuboffsetoffset_15_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_16", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthsuboffsetoffset_16 "Std.Time.instHSubOffsetOffset_16" = { obj(p_l_std_time_insthsuboffsetoffset_16_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_17", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthsuboffsetoffset_17 "Std.Time.instHSubOffsetOffset_17" = { obj(p_l_std_time_insthsuboffsetoffset_17_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_18", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthsuboffsetoffset_18 "Std.Time.instHSubOffsetOffset_18" = { obj(p_l_std_time_insthsuboffsetoffset_18_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_19", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthsuboffsetoffset_19 "Std.Time.instHSubOffsetOffset_19" = { obj(p_l_std_time_insthsuboffsetoffset_19_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_2", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthsuboffsetoffset_2 "Std.Time.instHSubOffsetOffset_2" = { obj(p_l_std_time_insthsuboffsetoffset_2_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_20", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthsuboffsetoffset_20 "Std.Time.instHSubOffsetOffset_20" = { c_l_std_time_insthsuboffsetoffset_20_closed_0() } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_insthsuboffsetoffset_20_closed_0 "Std.Time.instHSubOffsetOffset_20._closed_0" = { obj(p_l_std_time_insthsuboffsetoffset_20_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_21", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthsuboffsetoffset_21 "Std.Time.instHSubOffsetOffset_21" = { c_l_std_time_insthsuboffsetoffset_14_closed_0() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_22", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthsuboffsetoffset_22 "Std.Time.instHSubOffsetOffset_22" = { obj(p_l_std_time_insthsuboffsetoffset_22_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_23", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthsuboffsetoffset_23 "Std.Time.instHSubOffsetOffset_23" = { obj(p_l_std_time_insthsuboffsetoffset_23_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_24", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthsuboffsetoffset_24 "Std.Time.instHSubOffsetOffset_24" = { obj(p_l_std_time_insthsuboffsetoffset_24_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_25", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthsuboffsetoffset_25 "Std.Time.instHSubOffsetOffset_25" = { obj(p_l_std_time_insthsuboffsetoffset_25_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_26", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthsuboffsetoffset_26 "Std.Time.instHSubOffsetOffset_26" = { obj(p_l_std_time_insthsuboffsetoffset_26_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_27", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthsuboffsetoffset_27 "Std.Time.instHSubOffsetOffset_27" = { c_l_std_time_insthsuboffsetoffset_20_closed_0() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_28", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthsuboffsetoffset_28 "Std.Time.instHSubOffsetOffset_28" = { obj(p_l_std_time_insthsuboffsetoffset_28_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_29", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthsuboffsetoffset_29 "Std.Time.instHSubOffsetOffset_29" = { obj(p_l_std_time_insthsuboffsetoffset_29_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_3", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthsuboffsetoffset_3 "Std.Time.instHSubOffsetOffset_3" = { obj(p_l_std_time_insthsuboffsetoffset_3_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_30", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthsuboffsetoffset_30 "Std.Time.instHSubOffsetOffset_30" = { obj(p_l_std_time_insthsuboffsetoffset_30_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_31", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthsuboffsetoffset_31 "Std.Time.instHSubOffsetOffset_31" = { obj(p_l_std_time_insthsuboffsetoffset_31_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_32", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthsuboffsetoffset_32 "Std.Time.instHSubOffsetOffset_32" = { obj(p_l_std_time_insthsuboffsetoffset_32_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_33", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthsuboffsetoffset_33 "Std.Time.instHSubOffsetOffset_33" = { obj(p_l_std_time_insthsuboffsetoffset_33_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_34", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthsuboffsetoffset_34 "Std.Time.instHSubOffsetOffset_34" = { obj(p_l_std_time_insthsuboffsetoffset_34_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_35", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthsuboffsetoffset_35 "Std.Time.instHSubOffsetOffset_35" = { obj(p_l_std_time_insthsuboffsetoffset_35_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_36", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthsuboffsetoffset_36 "Std.Time.instHSubOffsetOffset_36" = { obj(p_l_std_time_insthsuboffsetoffset_36_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_37", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthsuboffsetoffset_37 "Std.Time.instHSubOffsetOffset_37" = { obj(p_l_std_time_insthsuboffsetoffset_37_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_38", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthsuboffsetoffset_38 "Std.Time.instHSubOffsetOffset_38" = { obj(p_l_std_time_insthsuboffsetoffset_38_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_39", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthsuboffsetoffset_39 "Std.Time.instHSubOffsetOffset_39" = { obj(p_l_std_time_insthsuboffsetoffset_39_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_4", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthsuboffsetoffset_4 "Std.Time.instHSubOffsetOffset_4" = { obj(p_l_std_time_insthsuboffsetoffset_4_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_40", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthsuboffsetoffset_40 "Std.Time.instHSubOffsetOffset_40" = { obj(p_l_std_time_insthsuboffsetoffset_40_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_41", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthsuboffsetoffset_41 "Std.Time.instHSubOffsetOffset_41" = { obj(p_l_std_time_insthsuboffsetoffset_41_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_5", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthsuboffsetoffset_5 "Std.Time.instHSubOffsetOffset_5" = { obj(p_l_std_time_insthsuboffsetoffset_5_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_6", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthsuboffsetoffset_6 "Std.Time.instHSubOffsetOffset_6" = { obj(p_l_std_time_insthsuboffsetoffset_6_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_7", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthsuboffsetoffset_7 "Std.Time.instHSubOffsetOffset_7" = { obj(p_l_std_time_insthsuboffsetoffset_7_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_8", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthsuboffsetoffset_8 "Std.Time.instHSubOffsetOffset_8" = { obj(p_l_std_time_insthsuboffsetoffset_8_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_9", module = "Std.Time.Date.Basic")] pub c_l_std_time_insthsuboffsetoffset_9 "Std.Time.instHSubOffsetOffset_9" = { obj(p_l_std_time_insthsuboffsetoffset_9_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instOrdHourMarker", module = "Std.Time.Time.HourMarker")] pub c_l_std_time_instordhourmarker "Std.Time.instOrdHourMarker" = { obj(p_l_std_time_instordhourmarker_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Millisecond.instAddOffset", module = "Std.Time.Time.Unit.Millisecond")] pub c_l_std_time_millisecond_instaddoffset "Std.Time.Millisecond.instAddOffset" = { obj(p_l_int_add_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Millisecond.instHDivOffsetInt", module = "Std.Time.Time.Unit.Millisecond")] pub c_l_std_time_millisecond_insthdivoffsetint "Std.Time.Millisecond.instHDivOffsetInt" = { obj(p_l_std_time_millisecond_insthdivoffsetint_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Millisecond.instHDivOffsetNat", module = "Std.Time.Time.Unit.Millisecond")] pub c_l_std_time_millisecond_insthdivoffsetnat "Std.Time.Millisecond.instHDivOffsetNat" = { obj(p_l_std_time_millisecond_insthdivoffsetnat_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Millisecond.instHMulIntOffset", module = "Std.Time.Time.Unit.Millisecond")] pub c_l_std_time_millisecond_insthmulintoffset "Std.Time.Millisecond.instHMulIntOffset" = { obj(p_l_std_time_millisecond_insthmulintoffset_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Millisecond.instHMulNatOffset", module = "Std.Time.Time.Unit.Millisecond")] pub c_l_std_time_millisecond_insthmulnatoffset "Std.Time.Millisecond.instHMulNatOffset" = { obj(p_l_std_time_millisecond_insthmulnatoffset_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Millisecond.instHMulOffsetInt", module = "Std.Time.Time.Unit.Millisecond")] pub c_l_std_time_millisecond_insthmuloffsetint "Std.Time.Millisecond.instHMulOffsetInt" = { obj(p_l_std_time_millisecond_insthmuloffsetint_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Millisecond.instHMulOffsetNat", module = "Std.Time.Time.Unit.Millisecond")] pub c_l_std_time_millisecond_insthmuloffsetnat "Std.Time.Millisecond.instHMulOffsetNat" = { obj(p_l_std_time_millisecond_insthmuloffsetnat_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Millisecond.instInhabitedOffset", module = "Std.Time.Time.Unit.Millisecond")] pub c_l_std_time_millisecond_instinhabitedoffset "Std.Time.Millisecond.instInhabitedOffset" = { c_l_std_time_millisecond_instinhabitedoffset_aux_1_closed_0() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Millisecond.instInhabitedOffset._aux_1", module = "Std.Time.Time.Unit.Millisecond")] pub c_l_std_time_millisecond_instinhabitedoffset_aux_1 "Std.Time.Millisecond.instInhabitedOffset._aux_1" = { c_l_std_time_millisecond_instinhabitedoffset_aux_1_closed_0() } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_millisecond_instinhabitedoffset_aux_1_closed_0 "Std.Time.Millisecond.instInhabitedOffset._aux_1._closed_0" = {
        f_l_std_time_internal_instinhabitedunitval_default_redarg()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Millisecond.instInhabitedOrdinal", module = "Std.Time.Time.Unit.Millisecond")] pub c_l_std_time_millisecond_instinhabitedordinal "Std.Time.Millisecond.instInhabitedOrdinal" = {
        let v7635_x_1 = c_l_std_time_millisecond_instreprordinal_aux_1_closed_0();
        let v7634_x_1 = c_l_std_time_millisecond_instofnatordinal_aux_1_closed_4();
        let v7633_x_1 = c_l_std_time_millisecond_instofnatordinal_aux_1_closed_4();
        let v7632_x_1 = c_l_std_time_millisecond_instofnatordinal_aux_1_closed_4();
        let v7631_x_1 = c_l_std_time_millisecond_instreprordinal_aux_1_closed_0();
        let v7632_x_2 = f_lean_int_sub(&v7631_x_1, &v7631_x_1);
        let v7633_x_2 = f_lean_int_emod(&v7632_x_2, &v7632_x_1);
        let v7634_x_2 = f_lean_int_add(&v7633_x_2, &v7633_x_1);
        let v7635_x_2 = f_lean_int_emod(&v7634_x_2, &v7634_x_1);
        f_lean_int_add(&v7635_x_2, &v7635_x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Millisecond.instLEOffset", module = "Std.Time.Time.Unit.Millisecond")] pub c_l_std_time_millisecond_instleoffset "Std.Time.Millisecond.instLEOffset" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Millisecond.instLEOrdinal", module = "Std.Time.Time.Unit.Millisecond")] pub c_l_std_time_millisecond_instleordinal "Std.Time.Millisecond.instLEOrdinal" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Millisecond.instLTOffset", module = "Std.Time.Time.Unit.Millisecond")] pub c_l_std_time_millisecond_instltoffset "Std.Time.Millisecond.instLTOffset" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Millisecond.instLTOrdinal", module = "Std.Time.Time.Unit.Millisecond")] pub c_l_std_time_millisecond_instltordinal "Std.Time.Millisecond.instLTOrdinal" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Millisecond.instNegOffset", module = "Std.Time.Time.Unit.Millisecond")] pub c_l_std_time_millisecond_instnegoffset "Std.Time.Millisecond.instNegOffset" = { obj(p_l_int_neg_boxed_0()) } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_millisecond_instofnatordinal_aux_1_closed_4 "Std.Time.Millisecond.instOfNatOrdinal._aux_1._closed_4" = {
        let v7640_x_1 = nat(1);
        let x_1 = f_lean_nat_to_int(v7640_x_1.clone());
        let v7639_x_1 = c_l_std_time_millisecond_instreprordinal_aux_1_closed_0();
        let v7637_x_1 = nat(999);
        let v7638_x_1 = f_lean_nat_to_int(v7637_x_1.clone());
        let v7638_x_2 = c_l_std_time_millisecond_instreprordinal_aux_1_closed_0();
        let v7639_x_2 = f_lean_int_add(&v7638_x_2, &v7638_x_1);
        let x_2 = f_lean_int_sub(&v7639_x_2, &v7639_x_1);
        f_lean_int_add(&x_2, &x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Millisecond.instOrdOffset", module = "Std.Time.Time.Unit.Millisecond")] pub c_l_std_time_millisecond_instordoffset "Std.Time.Millisecond.instOrdOffset" = { obj(p_l_std_time_millisecond_instordoffset_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Millisecond.instOrdOrdinal", module = "Std.Time.Time.Unit.Millisecond")] pub c_l_std_time_millisecond_instordordinal "Std.Time.Millisecond.instOrdOrdinal" = { obj(p_l_std_time_millisecond_instordordinal_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Millisecond.instReprOffset", module = "Std.Time.Time.Unit.Millisecond")] pub c_l_std_time_millisecond_instreproffset "Std.Time.Millisecond.instReprOffset" = { c_l_std_time_millisecond_instreprordinal_closed_0() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Millisecond.instReprOrdinal", module = "Std.Time.Time.Unit.Millisecond")] pub c_l_std_time_millisecond_instreprordinal "Std.Time.Millisecond.instReprOrdinal" = { c_l_std_time_millisecond_instreprordinal_closed_0() } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_millisecond_instreprordinal_aux_1_closed_0 "Std.Time.Millisecond.instReprOrdinal._aux_1._closed_0" = { let x_1 = nat(0); f_lean_nat_to_int(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_millisecond_instreprordinal_closed_0 "Std.Time.Millisecond.instReprOrdinal._closed_0" = { obj(p_l_std_time_millisecond_instreprordinal_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Millisecond.instSubOffset", module = "Std.Time.Time.Unit.Millisecond")] pub c_l_std_time_millisecond_instsuboffset "Std.Time.Millisecond.instSubOffset" = { obj(p_l_int_sub_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Millisecond.instToStringOffset", module = "Std.Time.Time.Unit.Millisecond")] pub c_l_std_time_millisecond_insttostringoffset "Std.Time.Millisecond.instToStringOffset" = { obj(p_l_int_repr_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Minute.instAddOffset", module = "Std.Time.Time.Unit.Minute")] pub c_l_std_time_minute_instaddoffset "Std.Time.Minute.instAddOffset" = { obj(p_l_int_add_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Minute.instHDivOffsetInt", module = "Std.Time.Time.Unit.Minute")] pub c_l_std_time_minute_insthdivoffsetint "Std.Time.Minute.instHDivOffsetInt" = { obj(p_l_std_time_minute_insthdivoffsetint_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Minute.instHDivOffsetNat", module = "Std.Time.Time.Unit.Minute")] pub c_l_std_time_minute_insthdivoffsetnat "Std.Time.Minute.instHDivOffsetNat" = { obj(p_l_std_time_minute_insthdivoffsetnat_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Minute.instHMulIntOffset", module = "Std.Time.Time.Unit.Minute")] pub c_l_std_time_minute_insthmulintoffset "Std.Time.Minute.instHMulIntOffset" = { obj(p_l_std_time_minute_insthmulintoffset_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Minute.instHMulNatOffset", module = "Std.Time.Time.Unit.Minute")] pub c_l_std_time_minute_insthmulnatoffset "Std.Time.Minute.instHMulNatOffset" = { obj(p_l_std_time_minute_insthmulnatoffset_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Minute.instHMulOffsetInt", module = "Std.Time.Time.Unit.Minute")] pub c_l_std_time_minute_insthmuloffsetint "Std.Time.Minute.instHMulOffsetInt" = { obj(p_l_std_time_minute_insthmuloffsetint_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Minute.instHMulOffsetNat", module = "Std.Time.Time.Unit.Minute")] pub c_l_std_time_minute_insthmuloffsetnat "Std.Time.Minute.instHMulOffsetNat" = { obj(p_l_std_time_minute_insthmuloffsetnat_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Minute.instInhabitedOffset", module = "Std.Time.Time.Unit.Minute")] pub c_l_std_time_minute_instinhabitedoffset "Std.Time.Minute.instInhabitedOffset" = { c_l_std_time_minute_instinhabitedoffset_aux_1_closed_0() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Minute.instInhabitedOffset._aux_1", module = "Std.Time.Time.Unit.Minute")] pub c_l_std_time_minute_instinhabitedoffset_aux_1 "Std.Time.Minute.instInhabitedOffset._aux_1" = { c_l_std_time_minute_instinhabitedoffset_aux_1_closed_0() } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_minute_instinhabitedoffset_aux_1_closed_0 "Std.Time.Minute.instInhabitedOffset._aux_1._closed_0" = { f_l_std_time_internal_instinhabitedunitval_default_redarg() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Minute.instInhabitedOrdinal", module = "Std.Time.Time.Unit.Minute")] pub c_l_std_time_minute_instinhabitedordinal "Std.Time.Minute.instInhabitedOrdinal" = {
        let v7650_x_1 = c_l_std_time_minute_instreprordinal_aux_1_closed_0();
        let v7649_x_1 = c_l_std_time_minute_instofnatordinal_aux_1_closed_4();
        let v7648_x_1 = c_l_std_time_minute_instofnatordinal_aux_1_closed_4();
        let v7647_x_1 = c_l_std_time_minute_instofnatordinal_aux_1_closed_4();
        let v7646_x_1 = c_l_std_time_minute_instreprordinal_aux_1_closed_0();
        let v7647_x_2 = f_lean_int_sub(&v7646_x_1, &v7646_x_1);
        let v7648_x_2 = f_lean_int_emod(&v7647_x_2, &v7647_x_1);
        let v7649_x_2 = f_lean_int_add(&v7648_x_2, &v7648_x_1);
        let v7650_x_2 = f_lean_int_emod(&v7649_x_2, &v7649_x_1);
        f_lean_int_add(&v7650_x_2, &v7650_x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Minute.instLEOffset", module = "Std.Time.Time.Unit.Minute")] pub c_l_std_time_minute_instleoffset "Std.Time.Minute.instLEOffset" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Minute.instLEOrdinal", module = "Std.Time.Time.Unit.Minute")] pub c_l_std_time_minute_instleordinal "Std.Time.Minute.instLEOrdinal" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Minute.instLTOffset", module = "Std.Time.Time.Unit.Minute")] pub c_l_std_time_minute_instltoffset "Std.Time.Minute.instLTOffset" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Minute.instLTOrdinal", module = "Std.Time.Time.Unit.Minute")] pub c_l_std_time_minute_instltordinal "Std.Time.Minute.instLTOrdinal" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Minute.instNegOffset", module = "Std.Time.Time.Unit.Minute")] pub c_l_std_time_minute_instnegoffset "Std.Time.Minute.instNegOffset" = { obj(p_l_int_neg_boxed_0()) } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_minute_instofnatordinal_aux_1_closed_4 "Std.Time.Minute.instOfNatOrdinal._aux_1._closed_4" = {
        let v7655_x_1 = nat(1);
        let x_1 = f_lean_nat_to_int(v7655_x_1.clone());
        let v7654_x_1 = c_l_std_time_minute_instreprordinal_aux_1_closed_0();
        let v7652_x_1 = nat(59);
        let v7653_x_1 = f_lean_nat_to_int(v7652_x_1.clone());
        let v7653_x_2 = c_l_std_time_minute_instreprordinal_aux_1_closed_0();
        let v7654_x_2 = f_lean_int_add(&v7653_x_2, &v7653_x_1);
        let x_2 = f_lean_int_sub(&v7654_x_2, &v7654_x_1);
        f_lean_int_add(&x_2, &x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Minute.instOrdOffset", module = "Std.Time.Time.Unit.Minute")] pub c_l_std_time_minute_instordoffset "Std.Time.Minute.instOrdOffset" = { obj(p_l_std_time_minute_instordoffset_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Minute.instOrdOrdinal", module = "Std.Time.Time.Unit.Minute")] pub c_l_std_time_minute_instordordinal "Std.Time.Minute.instOrdOrdinal" = { obj(p_l_std_time_minute_instordordinal_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Minute.instReprOffset", module = "Std.Time.Time.Unit.Minute")] pub c_l_std_time_minute_instreproffset "Std.Time.Minute.instReprOffset" = { c_l_std_time_minute_instreprordinal_closed_0() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Minute.instReprOrdinal", module = "Std.Time.Time.Unit.Minute")] pub c_l_std_time_minute_instreprordinal "Std.Time.Minute.instReprOrdinal" = { c_l_std_time_minute_instreprordinal_closed_0() } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_minute_instreprordinal_aux_1_closed_0 "Std.Time.Minute.instReprOrdinal._aux_1._closed_0" = { let x_1 = nat(0); f_lean_nat_to_int(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_minute_instreprordinal_closed_0 "Std.Time.Minute.instReprOrdinal._closed_0" = { obj(p_l_std_time_minute_instreprordinal_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Minute.instSubOffset", module = "Std.Time.Time.Unit.Minute")] pub c_l_std_time_minute_instsuboffset "Std.Time.Minute.instSubOffset" = { obj(p_l_int_sub_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Minute.instToStringOffset", module = "Std.Time.Time.Unit.Minute")] pub c_l_std_time_minute_insttostringoffset "Std.Time.Minute.instToStringOffset" = { obj(p_l_int_repr_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Month.instAddOffset", module = "Std.Time.Date.Unit.Month")] pub c_l_std_time_month_instaddoffset "Std.Time.Month.instAddOffset" = { obj(p_l_int_add_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Month.instDivOffset", module = "Std.Time.Date.Unit.Month")] pub c_l_std_time_month_instdivoffset "Std.Time.Month.instDivOffset" = { obj(p_l_int_ediv_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Month.instInhabitedOffset", module = "Std.Time.Date.Unit.Month")] pub c_l_std_time_month_instinhabitedoffset "Std.Time.Month.instInhabitedOffset" = { c_l_std_time_month_instreprordinal_aux_1_closed_0() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Month.instInhabitedOffset._aux_1", module = "Std.Time.Date.Unit.Month")] pub c_l_std_time_month_instinhabitedoffset_aux_1 "Std.Time.Month.instInhabitedOffset._aux_1" = { c_l_std_time_month_instreprordinal_aux_1_closed_0() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Month.instInhabitedOrdinal", module = "Std.Time.Date.Unit.Month")] pub c_l_std_time_month_instinhabitedordinal "Std.Time.Month.instInhabitedOrdinal" = { c_l_std_time_month_instinhabitedordinal_closed_4() } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_month_instinhabitedordinal_closed_0 "Std.Time.Month.instInhabitedOrdinal._closed_0" = {
        let x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_0();
        f_lean_int_sub(&x_1, &x_1)
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_month_instinhabitedordinal_closed_4 "Std.Time.Month.instInhabitedOrdinal._closed_4" = {
        let x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_0();
        let v7664_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_4();
        let v7663_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_4();
        let v7662_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_4();
        let v7662_x_2 = c_l_std_time_month_instinhabitedordinal_closed_0();
        let v7663_x_2 = f_lean_int_emod(&v7662_x_2, &v7662_x_1);
        let v7664_x_2 = f_lean_int_add(&v7663_x_2, &v7663_x_1);
        let x_2 = f_lean_int_emod(&v7664_x_2, &v7664_x_1);
        f_lean_int_add(&x_2, &x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Month.instInhabitedQuarter", module = "Std.Time.Date.Unit.Month")] pub c_l_std_time_month_instinhabitedquarter "Std.Time.Month.instInhabitedQuarter" = {
        let v7668_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_0();
        let v7667_x_1 = c_l_std_time_month_instofnatquarter_aux_1_closed_3();
        let v7666_x_1 = c_l_std_time_month_instofnatquarter_aux_1_closed_3();
        let v7665_x_1 = c_l_std_time_month_instofnatquarter_aux_1_closed_3();
        let v7665_x_2 = c_l_std_time_month_instinhabitedordinal_closed_0();
        let v7666_x_2 = f_lean_int_emod(&v7665_x_2, &v7665_x_1);
        let v7667_x_2 = f_lean_int_add(&v7666_x_2, &v7666_x_1);
        let v7668_x_2 = f_lean_int_emod(&v7667_x_2, &v7667_x_1);
        f_lean_int_add(&v7668_x_2, &v7668_x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Month.instLEOffset", module = "Std.Time.Date.Unit.Month")] pub c_l_std_time_month_instleoffset "Std.Time.Month.instLEOffset" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Month.instLEOrdinal", module = "Std.Time.Date.Unit.Month")] pub c_l_std_time_month_instleordinal "Std.Time.Month.instLEOrdinal" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Month.instLEQuarter", module = "Std.Time.Date.Unit.Month")] pub c_l_std_time_month_instlequarter "Std.Time.Month.instLEQuarter" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Month.instLTOffset", module = "Std.Time.Date.Unit.Month")] pub c_l_std_time_month_instltoffset "Std.Time.Month.instLTOffset" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Month.instLTOrdinal", module = "Std.Time.Date.Unit.Month")] pub c_l_std_time_month_instltordinal "Std.Time.Month.instLTOrdinal" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Month.instLTQuarter", module = "Std.Time.Date.Unit.Month")] pub c_l_std_time_month_instltquarter "Std.Time.Month.instLTQuarter" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Month.instMulOffset", module = "Std.Time.Date.Unit.Month")] pub c_l_std_time_month_instmuloffset "Std.Time.Month.instMulOffset" = { obj(p_l_int_mul_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Month.instNegOffset", module = "Std.Time.Date.Unit.Month")] pub c_l_std_time_month_instnegoffset "Std.Time.Month.instNegOffset" = { obj(p_l_int_neg_boxed_0()) } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_month_instofnatordinal_aux_1_closed_0 "Std.Time.Month.instOfNatOrdinal._aux_1._closed_0" = { let x_1 = nat(1); f_lean_nat_to_int(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_month_instofnatordinal_aux_1_closed_1 "Std.Time.Month.instOfNatOrdinal._aux_1._closed_1" = { let x_1 = nat(11); f_lean_nat_to_int(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_month_instofnatordinal_aux_1_closed_4 "Std.Time.Month.instOfNatOrdinal._aux_1._closed_4" = {
        let x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_0();
        let v7672_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_0();
        let v7671_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_1();
        let v7671_x_2 = c_l_std_time_month_instofnatordinal_aux_1_closed_0();
        let v7672_x_2 = f_lean_int_add(&v7671_x_2, &v7671_x_1);
        let x_2 = f_lean_int_sub(&v7672_x_2, &v7672_x_1);
        f_lean_int_add(&x_2, &x_1)
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_month_instofnatquarter_aux_1_closed_0 "Std.Time.Month.instOfNatQuarter._aux_1._closed_0" = { let x_1 = nat(3); f_lean_nat_to_int(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_month_instofnatquarter_aux_1_closed_3 "Std.Time.Month.instOfNatQuarter._aux_1._closed_3" = {
        let x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_0();
        let v7674_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_0();
        let v7673_x_1 = c_l_std_time_month_instofnatquarter_aux_1_closed_0();
        let v7673_x_2 = c_l_std_time_month_instofnatordinal_aux_1_closed_0();
        let v7674_x_2 = f_lean_int_add(&v7673_x_2, &v7673_x_1);
        let x_2 = f_lean_int_sub(&v7674_x_2, &v7674_x_1);
        f_lean_int_add(&x_2, &x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Month.instOrdOffset", module = "Std.Time.Date.Unit.Month")] pub c_l_std_time_month_instordoffset "Std.Time.Month.instOrdOffset" = { obj(p_l_std_time_month_instordoffset_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Month.instOrdOrdinal", module = "Std.Time.Date.Unit.Month")] pub c_l_std_time_month_instordordinal "Std.Time.Month.instOrdOrdinal" = { obj(p_l_std_time_month_instordordinal_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Month.instOrdQuarter", module = "Std.Time.Date.Unit.Month")] pub c_l_std_time_month_instordquarter "Std.Time.Month.instOrdQuarter" = { obj(p_l_std_time_month_instordquarter_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Month.instReprOffset", module = "Std.Time.Date.Unit.Month")] pub c_l_std_time_month_instreproffset "Std.Time.Month.instReprOffset" = { c_l_std_time_month_instreprordinal_closed_0() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Month.instReprOrdinal", module = "Std.Time.Date.Unit.Month")] pub c_l_std_time_month_instreprordinal "Std.Time.Month.instReprOrdinal" = { c_l_std_time_month_instreprordinal_closed_0() } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_month_instreprordinal_aux_1_closed_0 "Std.Time.Month.instReprOrdinal._aux_1._closed_0" = { let x_1 = nat(0); f_lean_nat_to_int(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_month_instreprordinal_closed_0 "Std.Time.Month.instReprOrdinal._closed_0" = { obj(p_l_std_time_month_instreprordinal_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Month.instReprQuarter", module = "Std.Time.Date.Unit.Month")] pub c_l_std_time_month_instreprquarter "Std.Time.Month.instReprQuarter" = { c_l_std_time_month_instreprordinal_closed_0() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Month.instSubOffset", module = "Std.Time.Date.Unit.Month")] pub c_l_std_time_month_instsuboffset "Std.Time.Month.instSubOffset" = { obj(p_l_int_sub_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Month.instToStringOffset", module = "Std.Time.Date.Unit.Month")] pub c_l_std_time_month_insttostringoffset "Std.Time.Month.instToStringOffset" = { obj(p_l_int_repr_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Month.Ordinal.april", module = "Std.Time.Date.Unit.Month")] pub c_l_std_time_month_ordinal_april "Std.Time.Month.Ordinal.april" = {
        let v7685_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_0();
        let v7684_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_4();
        let v7683_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_4();
        let v7682_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_4();
        let v7681_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_0();
        let v7680_x_1 = nat(4);
        let v7681_x_2 = f_lean_nat_to_int(v7680_x_1.clone());
        let v7682_x_2 = f_lean_int_sub(&v7681_x_2, &v7681_x_1);
        let v7683_x_2 = f_lean_int_emod(&v7682_x_2, &v7682_x_1);
        let v7684_x_2 = f_lean_int_add(&v7683_x_2, &v7683_x_1);
        let v7685_x_2 = f_lean_int_emod(&v7684_x_2, &v7684_x_1);
        f_lean_int_add(&v7685_x_2, &v7685_x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Month.Ordinal.august", module = "Std.Time.Date.Unit.Month")] pub c_l_std_time_month_ordinal_august "Std.Time.Month.Ordinal.august" = {
        let v7691_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_0();
        let v7690_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_4();
        let v7689_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_4();
        let v7688_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_4();
        let v7687_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_0();
        let v7686_x_1 = nat(8);
        let v7687_x_2 = f_lean_nat_to_int(v7686_x_1.clone());
        let v7688_x_2 = f_lean_int_sub(&v7687_x_2, &v7687_x_1);
        let v7689_x_2 = f_lean_int_emod(&v7688_x_2, &v7688_x_1);
        let v7690_x_2 = f_lean_int_add(&v7689_x_2, &v7689_x_1);
        let v7691_x_2 = f_lean_int_emod(&v7690_x_2, &v7690_x_1);
        f_lean_int_add(&v7691_x_2, &v7691_x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Month.Ordinal.december", module = "Std.Time.Date.Unit.Month")] pub c_l_std_time_month_ordinal_december "Std.Time.Month.Ordinal.december" = {
        let v7697_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_0();
        let v7696_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_4();
        let v7695_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_4();
        let v7694_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_4();
        let v7693_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_0();
        let v7692_x_1 = nat(12);
        let v7693_x_2 = f_lean_nat_to_int(v7692_x_1.clone());
        let v7694_x_2 = f_lean_int_sub(&v7693_x_2, &v7693_x_1);
        let v7695_x_2 = f_lean_int_emod(&v7694_x_2, &v7694_x_1);
        let v7696_x_2 = f_lean_int_add(&v7695_x_2, &v7695_x_1);
        let v7697_x_2 = f_lean_int_emod(&v7696_x_2, &v7696_x_1);
        f_lean_int_add(&v7697_x_2, &v7697_x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Month.Ordinal.february", module = "Std.Time.Date.Unit.Month")] pub c_l_std_time_month_ordinal_february "Std.Time.Month.Ordinal.february" = {
        let v7703_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_0();
        let v7702_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_4();
        let v7701_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_4();
        let v7700_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_4();
        let v7699_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_0();
        let v7698_x_1 = nat(2);
        let v7699_x_2 = f_lean_nat_to_int(v7698_x_1.clone());
        let v7700_x_2 = f_lean_int_sub(&v7699_x_2, &v7699_x_1);
        let v7701_x_2 = f_lean_int_emod(&v7700_x_2, &v7700_x_1);
        let v7702_x_2 = f_lean_int_add(&v7701_x_2, &v7701_x_1);
        let v7703_x_2 = f_lean_int_emod(&v7702_x_2, &v7702_x_1);
        f_lean_int_add(&v7703_x_2, &v7703_x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Month.Ordinal.january", module = "Std.Time.Date.Unit.Month")] pub c_l_std_time_month_ordinal_january "Std.Time.Month.Ordinal.january" = { c_l_std_time_month_instinhabitedordinal_closed_4() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Month.Ordinal.july", module = "Std.Time.Date.Unit.Month")] pub c_l_std_time_month_ordinal_july "Std.Time.Month.Ordinal.july" = {
        let v7709_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_0();
        let v7708_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_4();
        let v7707_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_4();
        let v7706_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_4();
        let v7705_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_0();
        let v7704_x_1 = nat(7);
        let v7705_x_2 = f_lean_nat_to_int(v7704_x_1.clone());
        let v7706_x_2 = f_lean_int_sub(&v7705_x_2, &v7705_x_1);
        let v7707_x_2 = f_lean_int_emod(&v7706_x_2, &v7706_x_1);
        let v7708_x_2 = f_lean_int_add(&v7707_x_2, &v7707_x_1);
        let v7709_x_2 = f_lean_int_emod(&v7708_x_2, &v7708_x_1);
        f_lean_int_add(&v7709_x_2, &v7709_x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Month.Ordinal.june", module = "Std.Time.Date.Unit.Month")] pub c_l_std_time_month_ordinal_june "Std.Time.Month.Ordinal.june" = {
        let v7715_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_0();
        let v7714_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_4();
        let v7713_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_4();
        let v7712_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_4();
        let v7711_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_0();
        let v7710_x_1 = nat(6);
        let v7711_x_2 = f_lean_nat_to_int(v7710_x_1.clone());
        let v7712_x_2 = f_lean_int_sub(&v7711_x_2, &v7711_x_1);
        let v7713_x_2 = f_lean_int_emod(&v7712_x_2, &v7712_x_1);
        let v7714_x_2 = f_lean_int_add(&v7713_x_2, &v7713_x_1);
        let v7715_x_2 = f_lean_int_emod(&v7714_x_2, &v7714_x_1);
        f_lean_int_add(&v7715_x_2, &v7715_x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Month.Ordinal.march", module = "Std.Time.Date.Unit.Month")] pub c_l_std_time_month_ordinal_march "Std.Time.Month.Ordinal.march" = {
        let v7720_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_0();
        let v7719_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_4();
        let v7718_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_4();
        let v7717_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_4();
        let v7716_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_0();
        let v7716_x_2 = c_l_std_time_month_instofnatquarter_aux_1_closed_0();
        let v7717_x_2 = f_lean_int_sub(&v7716_x_2, &v7716_x_1);
        let v7718_x_2 = f_lean_int_emod(&v7717_x_2, &v7717_x_1);
        let v7719_x_2 = f_lean_int_add(&v7718_x_2, &v7718_x_1);
        let v7720_x_2 = f_lean_int_emod(&v7719_x_2, &v7719_x_1);
        f_lean_int_add(&v7720_x_2, &v7720_x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Month.Ordinal.may", module = "Std.Time.Date.Unit.Month")] pub c_l_std_time_month_ordinal_may "Std.Time.Month.Ordinal.may" = {
        let v7726_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_0();
        let v7725_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_4();
        let v7724_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_4();
        let v7723_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_4();
        let v7722_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_0();
        let v7721_x_1 = nat(5);
        let v7722_x_2 = f_lean_nat_to_int(v7721_x_1.clone());
        let v7723_x_2 = f_lean_int_sub(&v7722_x_2, &v7722_x_1);
        let v7724_x_2 = f_lean_int_emod(&v7723_x_2, &v7723_x_1);
        let v7725_x_2 = f_lean_int_add(&v7724_x_2, &v7724_x_1);
        let v7726_x_2 = f_lean_int_emod(&v7725_x_2, &v7725_x_1);
        f_lean_int_add(&v7726_x_2, &v7726_x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Month.Ordinal.november", module = "Std.Time.Date.Unit.Month")] pub c_l_std_time_month_ordinal_november "Std.Time.Month.Ordinal.november" = {
        let v7731_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_0();
        let v7730_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_4();
        let v7729_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_4();
        let v7728_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_4();
        let v7727_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_0();
        let v7727_x_2 = c_l_std_time_month_instofnatordinal_aux_1_closed_1();
        let v7728_x_2 = f_lean_int_sub(&v7727_x_2, &v7727_x_1);
        let v7729_x_2 = f_lean_int_emod(&v7728_x_2, &v7728_x_1);
        let v7730_x_2 = f_lean_int_add(&v7729_x_2, &v7729_x_1);
        let v7731_x_2 = f_lean_int_emod(&v7730_x_2, &v7730_x_1);
        f_lean_int_add(&v7731_x_2, &v7731_x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Month.Ordinal.october", module = "Std.Time.Date.Unit.Month")] pub c_l_std_time_month_ordinal_october "Std.Time.Month.Ordinal.october" = {
        let v7737_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_0();
        let v7736_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_4();
        let v7735_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_4();
        let v7734_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_4();
        let v7733_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_0();
        let v7732_x_1 = nat(10);
        let v7733_x_2 = f_lean_nat_to_int(v7732_x_1.clone());
        let v7734_x_2 = f_lean_int_sub(&v7733_x_2, &v7733_x_1);
        let v7735_x_2 = f_lean_int_emod(&v7734_x_2, &v7734_x_1);
        let v7736_x_2 = f_lean_int_add(&v7735_x_2, &v7735_x_1);
        let v7737_x_2 = f_lean_int_emod(&v7736_x_2, &v7736_x_1);
        f_lean_int_add(&v7737_x_2, &v7737_x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Month.Ordinal.ofNat._auto_1", module = "Std.Time.Date.Unit.Month")] pub c_l_std_time_month_ordinal_ofnat_auto_1 "Std.Time.Month.Ordinal.ofNat._auto_1" = {
        let v7743_x_1 = c_l_std_time_month_ordinal_ofnat_auto_1_closed_5();
        let v7743_x_2 = c_l_std_time_month_ordinal_ofnat_auto_1_closed_9();
        let v7743_x_3 = boxed(2);
        let v7744_x_1 = ctor(1, [v7743_x_3.clone(), v7743_x_2.clone(), v7743_x_1.clone()], 0).finish();
        let v7744_x_2 = c_l_std_time_month_ordinal_ofnat_auto_1_closed_5();
        let v7745_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v7744_x_2.clone()).push(v7744_x_1.clone()));
        let v7742_x_1 = s("optConfig");
        let v7742_x_2 = c_l_std_time_month_ordinal_ofnat_auto_1_closed_2();
        let v7742_x_3 = c_l_std_time_month_ordinal_ofnat_auto_1_closed_1();
        let v7742_x_4 = c_l_std_time_month_ordinal_ofnat_auto_1_closed_0();
        let v7745_x_2 = f_l_lean_name_mkstr4(v7742_x_4.clone(), v7742_x_3.clone(), v7742_x_2.clone(), v7742_x_1.clone());
        let v7745_x_3 = boxed(2);
        let v7746_x_1 = ctor(1, [v7745_x_3.clone(), v7745_x_2.clone(), v7745_x_1.clone()], 0).finish();
        let v7739_x_1 = c_l_std_time_month_ordinal_ofnat_auto_1_closed_10();
        let v7740_x_1 = f_l_lean_mkatom(v7739_x_1.clone());
        let v7740_x_2 = c_l_std_time_month_ordinal_ofnat_auto_1_closed_5();
        let v7746_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v7740_x_2.clone()).push(v7740_x_1.clone()));
        let v7747_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v7746_x_2.clone()).push(v7746_x_1.clone()));
        let v7738_x_1 = c_l_std_time_month_ordinal_ofnat_auto_1_closed_10();
        let v7738_x_2 = c_l_std_time_month_ordinal_ofnat_auto_1_closed_2();
        let v7738_x_3 = c_l_std_time_month_ordinal_ofnat_auto_1_closed_1();
        let v7738_x_4 = c_l_std_time_month_ordinal_ofnat_auto_1_closed_0();
        let v7747_x_2 = f_l_lean_name_mkstr4(v7738_x_4.clone(), v7738_x_3.clone(), v7738_x_2.clone(), v7738_x_1.clone());
        let v7747_x_3 = boxed(2);
        let v7748_x_1 = ctor(1, [v7747_x_3.clone(), v7747_x_2.clone(), v7747_x_1.clone()], 0).finish();
        let v7748_x_2 = c_l_std_time_month_ordinal_ofnat_auto_1_closed_5();
        let v7749_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v7748_x_2.clone()).push(v7748_x_1.clone()));
        let v7749_x_2 = c_l_std_time_month_ordinal_ofnat_auto_1_closed_9();
        let v7749_x_3 = boxed(2);
        let v7750_x_1 = ctor(1, [v7749_x_3.clone(), v7749_x_2.clone(), v7749_x_1.clone()], 0).finish();
        let v7750_x_2 = c_l_std_time_month_ordinal_ofnat_auto_1_closed_5();
        let v7751_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v7750_x_2.clone()).push(v7750_x_1.clone()));
        let v7757_x_1 = s("tacticSeq1Indented");
        let v7757_x_2 = c_l_std_time_month_ordinal_ofnat_auto_1_closed_2();
        let v7757_x_3 = c_l_std_time_month_ordinal_ofnat_auto_1_closed_1();
        let v7757_x_4 = c_l_std_time_month_ordinal_ofnat_auto_1_closed_0();
        let v7751_x_2 = f_l_lean_name_mkstr4(v7757_x_4.clone(), v7757_x_3.clone(), v7757_x_2.clone(), v7757_x_1.clone());
        let v7751_x_3 = boxed(2);
        let v7752_x_1 = ctor(1, [v7751_x_3.clone(), v7751_x_2.clone(), v7751_x_1.clone()], 0).finish();
        let v7752_x_2 = c_l_std_time_month_ordinal_ofnat_auto_1_closed_5();
        let v7753_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v7752_x_2.clone()).push(v7752_x_1.clone()));
        let v7755_x_1 = s("tacticSeq");
        let v7755_x_2 = c_l_std_time_month_ordinal_ofnat_auto_1_closed_2();
        let v7755_x_3 = c_l_std_time_month_ordinal_ofnat_auto_1_closed_1();
        let v7755_x_4 = c_l_std_time_month_ordinal_ofnat_auto_1_closed_0();
        let v7753_x_2 = f_l_lean_name_mkstr4(v7755_x_4.clone(), v7755_x_3.clone(), v7755_x_2.clone(), v7755_x_1.clone());
        let v7753_x_3 = boxed(2);
        ctor(1, [v7753_x_3.clone(), v7753_x_2.clone(), v7753_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_month_ordinal_ofnat_auto_1_closed_0 "Std.Time.Month.Ordinal.ofNat._auto_1._closed_0" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_month_ordinal_ofnat_auto_1_closed_1 "Std.Time.Month.Ordinal.ofNat._auto_1._closed_1" = { s("Parser") } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_month_ordinal_ofnat_auto_1_closed_10 "Std.Time.Month.Ordinal.ofNat._auto_1._closed_10" = { s("decide") } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_month_ordinal_ofnat_auto_1_closed_2 "Std.Time.Month.Ordinal.ofNat._auto_1._closed_2" = { s("Tactic") } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_month_ordinal_ofnat_auto_1_closed_5 "Std.Time.Month.Ordinal.ofNat._auto_1._closed_5" = { let _x_1 = nat(0); obj(lean_obj::LArray::<lean_obj::Obj>::new()) } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_month_ordinal_ofnat_auto_1_closed_9 "Std.Time.Month.Ordinal.ofNat._auto_1._closed_9" = { let x_1 = s("null"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Month.Ordinal.september", module = "Std.Time.Date.Unit.Month")] pub c_l_std_time_month_ordinal_september "Std.Time.Month.Ordinal.september" = {
        let v7764_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_0();
        let v7763_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_4();
        let v7762_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_4();
        let v7761_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_4();
        let v7760_x_1 = c_l_std_time_month_instofnatordinal_aux_1_closed_0();
        let v7759_x_1 = nat(9);
        let v7760_x_2 = f_lean_nat_to_int(v7759_x_1.clone());
        let v7761_x_2 = f_lean_int_sub(&v7760_x_2, &v7760_x_1);
        let v7762_x_2 = f_lean_int_emod(&v7761_x_2, &v7761_x_1);
        let v7763_x_2 = f_lean_int_add(&v7762_x_2, &v7762_x_1);
        let v7764_x_2 = f_lean_int_emod(&v7763_x_2, &v7763_x_1);
        f_lean_int_add(&v7764_x_2, &v7764_x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Nanosecond.instAddOffset", module = "Std.Time.Time.Unit.Nanosecond")] pub c_l_std_time_nanosecond_instaddoffset "Std.Time.Nanosecond.instAddOffset" = { obj(p_l_int_add_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Nanosecond.instHDivOffsetInt", module = "Std.Time.Time.Unit.Nanosecond")] pub c_l_std_time_nanosecond_insthdivoffsetint "Std.Time.Nanosecond.instHDivOffsetInt" = { obj(p_l_std_time_nanosecond_insthdivoffsetint_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Nanosecond.instHDivOffsetNat", module = "Std.Time.Time.Unit.Nanosecond")] pub c_l_std_time_nanosecond_insthdivoffsetnat "Std.Time.Nanosecond.instHDivOffsetNat" = { obj(p_l_std_time_nanosecond_insthdivoffsetnat_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Nanosecond.instHMulIntOffset", module = "Std.Time.Time.Unit.Nanosecond")] pub c_l_std_time_nanosecond_insthmulintoffset "Std.Time.Nanosecond.instHMulIntOffset" = { obj(p_l_std_time_nanosecond_insthmulintoffset_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Nanosecond.instHMulNatOffset", module = "Std.Time.Time.Unit.Nanosecond")] pub c_l_std_time_nanosecond_insthmulnatoffset "Std.Time.Nanosecond.instHMulNatOffset" = { obj(p_l_std_time_nanosecond_insthmulnatoffset_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Nanosecond.instHMulOffsetInt", module = "Std.Time.Time.Unit.Nanosecond")] pub c_l_std_time_nanosecond_insthmuloffsetint "Std.Time.Nanosecond.instHMulOffsetInt" = { obj(p_l_std_time_nanosecond_insthmuloffsetint_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Nanosecond.instHMulOffsetNat", module = "Std.Time.Time.Unit.Nanosecond")] pub c_l_std_time_nanosecond_insthmuloffsetnat "Std.Time.Nanosecond.instHMulOffsetNat" = { obj(p_l_std_time_nanosecond_insthmuloffsetnat_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Nanosecond.instInhabitedOffset", module = "Std.Time.Time.Unit.Nanosecond")] pub c_l_std_time_nanosecond_instinhabitedoffset "Std.Time.Nanosecond.instInhabitedOffset" = { c_l_std_time_nanosecond_instinhabitedoffset_aux_1_closed_0() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Nanosecond.instInhabitedOffset._aux_1", module = "Std.Time.Time.Unit.Nanosecond")] pub c_l_std_time_nanosecond_instinhabitedoffset_aux_1 "Std.Time.Nanosecond.instInhabitedOffset._aux_1" = { c_l_std_time_nanosecond_instinhabitedoffset_aux_1_closed_0() } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_nanosecond_instinhabitedoffset_aux_1_closed_0 "Std.Time.Nanosecond.instInhabitedOffset._aux_1._closed_0" = {
        f_l_std_time_internal_instinhabitedunitval_default_redarg()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Nanosecond.instInhabitedOrdinal", module = "Std.Time.Time.Unit.Nanosecond")] pub c_l_std_time_nanosecond_instinhabitedordinal "Std.Time.Nanosecond.instInhabitedOrdinal" = { let v7766_x_1 = nat(0); f_lean_nat_to_int(v7766_x_1.clone()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Nanosecond.instInhabitedSpan", module = "Std.Time.Time.Unit.Nanosecond")] pub c_l_std_time_nanosecond_instinhabitedspan "Std.Time.Nanosecond.instInhabitedSpan" = { c_l_std_time_nanosecond_instreprordinal_aux_1_closed_0() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Nanosecond.instLEOffset", module = "Std.Time.Time.Unit.Nanosecond")] pub c_l_std_time_nanosecond_instleoffset "Std.Time.Nanosecond.instLEOffset" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Nanosecond.instLEOrdinal", module = "Std.Time.Time.Unit.Nanosecond")] pub c_l_std_time_nanosecond_instleordinal "Std.Time.Nanosecond.instLEOrdinal" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Nanosecond.instLESpan", module = "Std.Time.Time.Unit.Nanosecond")] pub c_l_std_time_nanosecond_instlespan "Std.Time.Nanosecond.instLESpan" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Nanosecond.instLTOffset", module = "Std.Time.Time.Unit.Nanosecond")] pub c_l_std_time_nanosecond_instltoffset "Std.Time.Nanosecond.instLTOffset" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Nanosecond.instLTOrdinal", module = "Std.Time.Time.Unit.Nanosecond")] pub c_l_std_time_nanosecond_instltordinal "Std.Time.Nanosecond.instLTOrdinal" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Nanosecond.instLTSpan", module = "Std.Time.Time.Unit.Nanosecond")] pub c_l_std_time_nanosecond_instltspan "Std.Time.Nanosecond.instLTSpan" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Nanosecond.instNegOffset", module = "Std.Time.Time.Unit.Nanosecond")] pub c_l_std_time_nanosecond_instnegoffset "Std.Time.Nanosecond.instNegOffset" = { obj(p_l_int_neg_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Nanosecond.instOrdOffset", module = "Std.Time.Time.Unit.Nanosecond")] pub c_l_std_time_nanosecond_instordoffset "Std.Time.Nanosecond.instOrdOffset" = { obj(p_l_std_time_nanosecond_instordoffset_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Nanosecond.instOrdOrdinal", module = "Std.Time.Time.Unit.Nanosecond")] pub c_l_std_time_nanosecond_instordordinal "Std.Time.Nanosecond.instOrdOrdinal" = { obj(p_l_std_time_nanosecond_instordordinal_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Nanosecond.instOrdSpan", module = "Std.Time.Time.Unit.Nanosecond")] pub c_l_std_time_nanosecond_instordspan "Std.Time.Nanosecond.instOrdSpan" = { obj(p_l_std_time_nanosecond_instordspan_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Nanosecond.instReprOffset", module = "Std.Time.Time.Unit.Nanosecond")] pub c_l_std_time_nanosecond_instreproffset "Std.Time.Nanosecond.instReprOffset" = { c_l_std_time_nanosecond_instreprordinal_closed_0() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Nanosecond.instReprOrdinal", module = "Std.Time.Time.Unit.Nanosecond")] pub c_l_std_time_nanosecond_instreprordinal "Std.Time.Nanosecond.instReprOrdinal" = { c_l_std_time_nanosecond_instreprordinal_closed_0() } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_nanosecond_instreprordinal_aux_1_closed_0 "Std.Time.Nanosecond.instReprOrdinal._aux_1._closed_0" = { let x_1 = nat(0); f_lean_nat_to_int(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_nanosecond_instreprordinal_closed_0 "Std.Time.Nanosecond.instReprOrdinal._closed_0" = { obj(p_l_std_time_nanosecond_instreprordinal_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Nanosecond.instReprSpan", module = "Std.Time.Time.Unit.Nanosecond")] pub c_l_std_time_nanosecond_instreprspan "Std.Time.Nanosecond.instReprSpan" = { c_l_std_time_nanosecond_instreprordinal_closed_0() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Nanosecond.instSubOffset", module = "Std.Time.Time.Unit.Nanosecond")] pub c_l_std_time_nanosecond_instsuboffset "Std.Time.Nanosecond.instSubOffset" = { obj(p_l_int_sub_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Nanosecond.instToStringOffset", module = "Std.Time.Time.Unit.Nanosecond")] pub c_l_std_time_nanosecond_insttostringoffset "Std.Time.Nanosecond.instToStringOffset" = { obj(p_l_int_repr_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Nanosecond.Ordinal.instInhabitedOfDay", module = "Std.Time.Time.Unit.Nanosecond")] pub c_l_std_time_nanosecond_ordinal_instinhabitedofday "Std.Time.Nanosecond.Ordinal.instInhabitedOfDay" = { c_l_std_time_nanosecond_instreprordinal_aux_1_closed_0() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Nanosecond.Ordinal.instLEOfDay", module = "Std.Time.Time.Unit.Nanosecond")] pub c_l_std_time_nanosecond_ordinal_instleofday "Std.Time.Nanosecond.Ordinal.instLEOfDay" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Nanosecond.Ordinal.instLTOfDay", module = "Std.Time.Time.Unit.Nanosecond")] pub c_l_std_time_nanosecond_ordinal_instltofday "Std.Time.Nanosecond.Ordinal.instLTOfDay" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Nanosecond.Ordinal.instOrdOfDay", module = "Std.Time.Time.Unit.Nanosecond")] pub c_l_std_time_nanosecond_ordinal_instordofday "Std.Time.Nanosecond.Ordinal.instOrdOfDay" = { obj(p_l_std_time_nanosecond_ordinal_instordofday_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Nanosecond.Ordinal.instReprOfDay", module = "Std.Time.Time.Unit.Nanosecond")] pub c_l_std_time_nanosecond_ordinal_instreprofday "Std.Time.Nanosecond.Ordinal.instReprOfDay" = { c_l_std_time_nanosecond_instreprordinal_closed_0() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Second.instAddOffset", module = "Std.Time.Time.Unit.Second")] pub c_l_std_time_second_instaddoffset "Std.Time.Second.instAddOffset" = { obj(p_l_int_add_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Second.instHDivOffsetInt", module = "Std.Time.Time.Unit.Second")] pub c_l_std_time_second_insthdivoffsetint "Std.Time.Second.instHDivOffsetInt" = { obj(p_l_std_time_second_insthdivoffsetint_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Second.instHDivOffsetNat", module = "Std.Time.Time.Unit.Second")] pub c_l_std_time_second_insthdivoffsetnat "Std.Time.Second.instHDivOffsetNat" = { obj(p_l_std_time_second_insthdivoffsetnat_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Second.instHMulIntOffset", module = "Std.Time.Time.Unit.Second")] pub c_l_std_time_second_insthmulintoffset "Std.Time.Second.instHMulIntOffset" = { obj(p_l_std_time_second_insthmulintoffset_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Second.instHMulNatOffset", module = "Std.Time.Time.Unit.Second")] pub c_l_std_time_second_insthmulnatoffset "Std.Time.Second.instHMulNatOffset" = { obj(p_l_std_time_second_insthmulnatoffset_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Second.instHMulOffsetInt", module = "Std.Time.Time.Unit.Second")] pub c_l_std_time_second_insthmuloffsetint "Std.Time.Second.instHMulOffsetInt" = { obj(p_l_std_time_second_insthmuloffsetint_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Second.instHMulOffsetNat", module = "Std.Time.Time.Unit.Second")] pub c_l_std_time_second_insthmuloffsetnat "Std.Time.Second.instHMulOffsetNat" = { obj(p_l_std_time_second_insthmuloffsetnat_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Second.instInhabitedOffset", module = "Std.Time.Time.Unit.Second")] pub c_l_std_time_second_instinhabitedoffset "Std.Time.Second.instInhabitedOffset" = { c_l_std_time_second_instinhabitedoffset_aux_1_closed_0() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Second.instInhabitedOffset._aux_1", module = "Std.Time.Time.Unit.Second")] pub c_l_std_time_second_instinhabitedoffset_aux_1 "Std.Time.Second.instInhabitedOffset._aux_1" = { c_l_std_time_second_instinhabitedoffset_aux_1_closed_0() } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_second_instinhabitedoffset_aux_1_closed_0 "Std.Time.Second.instInhabitedOffset._aux_1._closed_0" = { f_l_std_time_internal_instinhabitedunitval_default_redarg() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Second.instLEOffset", module = "Std.Time.Time.Unit.Second")] pub c_l_std_time_second_instleoffset "Std.Time.Second.instLEOffset" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Second.instLTOffset", module = "Std.Time.Time.Unit.Second")] pub c_l_std_time_second_instltoffset "Std.Time.Second.instLTOffset" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Second.instNegOffset", module = "Std.Time.Time.Unit.Second")] pub c_l_std_time_second_instnegoffset "Std.Time.Second.instNegOffset" = { obj(p_l_int_neg_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Second.instOrdOffset", module = "Std.Time.Time.Unit.Second")] pub c_l_std_time_second_instordoffset "Std.Time.Second.instOrdOffset" = { obj(p_l_std_time_second_instordoffset_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Second.instReprOffset", module = "Std.Time.Time.Unit.Second")] pub c_l_std_time_second_instreproffset "Std.Time.Second.instReprOffset" = { obj(p_l_std_time_second_instreproffset_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Second.instSubOffset", module = "Std.Time.Time.Unit.Second")] pub c_l_std_time_second_instsuboffset "Std.Time.Second.instSubOffset" = { obj(p_l_int_sub_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Second.instToStringOffset", module = "Std.Time.Time.Unit.Second")] pub c_l_std_time_second_insttostringoffset "Std.Time.Second.instToStringOffset" = { obj(p_l_int_repr_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Week.Aligned.instInhabitedOrdinal", module = "Std.Time.Date.Unit.Week")] pub c_l_std_time_week_aligned_instinhabitedordinal "Std.Time.Week.Aligned.instInhabitedOrdinal" = {
        let v7890_x_1 = c_l_std_time_week_ofyear_instofnatordinal_aux_1_closed_0();
        let v7889_x_1 = c_l_std_time_week_aligned_instofnatordinal_aux_1_closed_3();
        let v7888_x_1 = c_l_std_time_week_aligned_instofnatordinal_aux_1_closed_3();
        let v7887_x_1 = c_l_std_time_week_aligned_instofnatordinal_aux_1_closed_3();
        let v7887_x_2 = c_l_std_time_week_ofyear_instinhabitedordinal_closed_0();
        let v7888_x_2 = f_lean_int_emod(&v7887_x_2, &v7887_x_1);
        let v7889_x_2 = f_lean_int_add(&v7888_x_2, &v7888_x_1);
        let v7890_x_2 = f_lean_int_emod(&v7889_x_2, &v7889_x_1);
        f_lean_int_add(&v7890_x_2, &v7890_x_1)
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_week_aligned_instofnatordinal_aux_1_closed_3 "Std.Time.Week.Aligned.instOfNatOrdinal._aux_1._closed_3" = {
        let x_1 = c_l_std_time_week_ofyear_instofnatordinal_aux_1_closed_0();
        let v7893_x_1 = c_l_std_time_week_ofyear_instofnatordinal_aux_1_closed_0();
        let v7891_x_1 = nat(4);
        let v7892_x_1 = f_lean_nat_to_int(v7891_x_1.clone());
        let v7892_x_2 = c_l_std_time_week_ofyear_instofnatordinal_aux_1_closed_0();
        let v7893_x_2 = f_lean_int_add(&v7892_x_2, &v7892_x_1);
        let x_2 = f_lean_int_sub(&v7893_x_2, &v7893_x_1);
        f_lean_int_add(&x_2, &x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Week.Aligned.instOrdOrdinal", module = "Std.Time.Date.Unit.Week")] pub c_l_std_time_week_aligned_instordordinal "Std.Time.Week.Aligned.instOrdOrdinal" = { obj(p_l_std_time_week_aligned_instordordinal_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Week.Aligned.instReprOrdinal", module = "Std.Time.Date.Unit.Week")] pub c_l_std_time_week_aligned_instreprordinal "Std.Time.Week.Aligned.instReprOrdinal" = { c_l_std_time_week_instreproffset_closed_0() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Week.instAddOffset", module = "Std.Time.Date.Unit.Week")] pub c_l_std_time_week_instaddoffset "Std.Time.Week.instAddOffset" = { obj(p_l_int_add_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Week.instHDivOffsetInt", module = "Std.Time.Date.Unit.Week")] pub c_l_std_time_week_insthdivoffsetint "Std.Time.Week.instHDivOffsetInt" = { obj(p_l_std_time_week_insthdivoffsetint_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Week.instHDivOffsetNat", module = "Std.Time.Date.Unit.Week")] pub c_l_std_time_week_insthdivoffsetnat "Std.Time.Week.instHDivOffsetNat" = { obj(p_l_std_time_week_insthdivoffsetnat_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Week.instHMulIntOffset", module = "Std.Time.Date.Unit.Week")] pub c_l_std_time_week_insthmulintoffset "Std.Time.Week.instHMulIntOffset" = { obj(p_l_std_time_week_insthmulintoffset_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Week.instHMulNatOffset", module = "Std.Time.Date.Unit.Week")] pub c_l_std_time_week_insthmulnatoffset "Std.Time.Week.instHMulNatOffset" = { obj(p_l_std_time_week_insthmulnatoffset_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Week.instHMulOffsetInt", module = "Std.Time.Date.Unit.Week")] pub c_l_std_time_week_insthmuloffsetint "Std.Time.Week.instHMulOffsetInt" = { obj(p_l_std_time_week_insthmuloffsetint_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Week.instHMulOffsetNat", module = "Std.Time.Date.Unit.Week")] pub c_l_std_time_week_insthmuloffsetnat "Std.Time.Week.instHMulOffsetNat" = { obj(p_l_std_time_week_insthmuloffsetnat_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Week.instInhabitedOffset", module = "Std.Time.Date.Unit.Week")] pub c_l_std_time_week_instinhabitedoffset "Std.Time.Week.instInhabitedOffset" = { c_l_std_time_week_instinhabitedoffset_aux_1_closed_0() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Week.instInhabitedOffset._aux_1", module = "Std.Time.Date.Unit.Week")] pub c_l_std_time_week_instinhabitedoffset_aux_1 "Std.Time.Week.instInhabitedOffset._aux_1" = { c_l_std_time_week_instinhabitedoffset_aux_1_closed_0() } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_week_instinhabitedoffset_aux_1_closed_0 "Std.Time.Week.instInhabitedOffset._aux_1._closed_0" = { f_l_std_time_internal_instinhabitedunitval_default_redarg() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Week.instInhabitedOrdinal", module = "Std.Time.Date.Unit.Week")] pub c_l_std_time_week_instinhabitedordinal "Std.Time.Week.instInhabitedOrdinal" = {
        let v7899_x_1 = c_l_std_time_week_ofyear_instofnatordinal_aux_1_closed_0();
        let v7898_x_1 = c_l_std_time_week_instofnatordinal_aux_1_closed_3();
        let v7897_x_1 = c_l_std_time_week_instofnatordinal_aux_1_closed_3();
        let v7896_x_1 = c_l_std_time_week_instofnatordinal_aux_1_closed_3();
        let v7896_x_2 = c_l_std_time_week_ofyear_instinhabitedordinal_closed_0();
        let v7897_x_2 = f_lean_int_emod(&v7896_x_2, &v7896_x_1);
        let v7898_x_2 = f_lean_int_add(&v7897_x_2, &v7897_x_1);
        let v7899_x_2 = f_lean_int_emod(&v7898_x_2, &v7898_x_1);
        f_lean_int_add(&v7899_x_2, &v7899_x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Week.instLEOffset", module = "Std.Time.Date.Unit.Week")] pub c_l_std_time_week_instleoffset "Std.Time.Week.instLEOffset" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Week.instLTOffset", module = "Std.Time.Date.Unit.Week")] pub c_l_std_time_week_instltoffset "Std.Time.Week.instLTOffset" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Week.instNegOffset", module = "Std.Time.Date.Unit.Week")] pub c_l_std_time_week_instnegoffset "Std.Time.Week.instNegOffset" = { obj(p_l_int_neg_boxed_0()) } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_week_instofnatordinal_aux_1_closed_3 "Std.Time.Week.instOfNatOrdinal._aux_1._closed_3" = {
        let x_1 = c_l_std_time_week_ofyear_instofnatordinal_aux_1_closed_0();
        let v7903_x_1 = c_l_std_time_week_ofyear_instofnatordinal_aux_1_closed_0();
        let v7901_x_1 = nat(5);
        let v7902_x_1 = f_lean_nat_to_int(v7901_x_1.clone());
        let v7902_x_2 = c_l_std_time_week_ofyear_instofnatordinal_aux_1_closed_0();
        let v7903_x_2 = f_lean_int_add(&v7902_x_2, &v7902_x_1);
        let x_2 = f_lean_int_sub(&v7903_x_2, &v7903_x_1);
        f_lean_int_add(&x_2, &x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Week.instOrdOffset", module = "Std.Time.Date.Unit.Week")] pub c_l_std_time_week_instordoffset "Std.Time.Week.instOrdOffset" = { obj(p_l_std_time_week_instordoffset_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Week.instOrdOrdinal", module = "Std.Time.Date.Unit.Week")] pub c_l_std_time_week_instordordinal "Std.Time.Week.instOrdOrdinal" = { obj(p_l_std_time_week_instordordinal_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Week.instReprOffset", module = "Std.Time.Date.Unit.Week")] pub c_l_std_time_week_instreproffset "Std.Time.Week.instReprOffset" = { c_l_std_time_week_instreproffset_closed_0() } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_week_instreproffset_closed_0 "Std.Time.Week.instReprOffset._closed_0" = { obj(p_l_std_time_week_instreproffset_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Week.instReprOrdinal", module = "Std.Time.Date.Unit.Week")] pub c_l_std_time_week_instreprordinal "Std.Time.Week.instReprOrdinal" = { c_l_std_time_week_instreproffset_closed_0() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Week.instSubOffset", module = "Std.Time.Date.Unit.Week")] pub c_l_std_time_week_instsuboffset "Std.Time.Week.instSubOffset" = { obj(p_l_int_sub_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Week.instToStringOffset", module = "Std.Time.Date.Unit.Week")] pub c_l_std_time_week_insttostringoffset "Std.Time.Week.instToStringOffset" = { obj(p_l_int_repr_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Week.OfYear.instInhabitedOrdinal", module = "Std.Time.Date.Unit.Week")] pub c_l_std_time_week_ofyear_instinhabitedordinal "Std.Time.Week.OfYear.instInhabitedOrdinal" = {
        let v7911_x_1 = c_l_std_time_week_ofyear_instofnatordinal_aux_1_closed_0();
        let v7910_x_1 = c_l_std_time_week_ofyear_instofnatordinal_aux_1_closed_4();
        let v7909_x_1 = c_l_std_time_week_ofyear_instofnatordinal_aux_1_closed_4();
        let v7908_x_1 = c_l_std_time_week_ofyear_instofnatordinal_aux_1_closed_4();
        let v7908_x_2 = c_l_std_time_week_ofyear_instinhabitedordinal_closed_0();
        let v7909_x_2 = f_lean_int_emod(&v7908_x_2, &v7908_x_1);
        let v7910_x_2 = f_lean_int_add(&v7909_x_2, &v7909_x_1);
        let v7911_x_2 = f_lean_int_emod(&v7910_x_2, &v7910_x_1);
        f_lean_int_add(&v7911_x_2, &v7911_x_1)
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_week_ofyear_instinhabitedordinal_closed_0 "Std.Time.Week.OfYear.instInhabitedOrdinal._closed_0" = {
        let x_1 = c_l_std_time_week_ofyear_instofnatordinal_aux_1_closed_0();
        f_lean_int_sub(&x_1, &x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Week.OfYear.instLEOrdinal", module = "Std.Time.Date.Unit.Week")] pub c_l_std_time_week_ofyear_instleordinal "Std.Time.Week.OfYear.instLEOrdinal" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Week.OfYear.instLTOrdinal", module = "Std.Time.Date.Unit.Week")] pub c_l_std_time_week_ofyear_instltordinal "Std.Time.Week.OfYear.instLTOrdinal" = { boxed(0) } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_week_ofyear_instofnatordinal_aux_1_closed_0 "Std.Time.Week.OfYear.instOfNatOrdinal._aux_1._closed_0" = { let x_1 = nat(1); f_lean_nat_to_int(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_week_ofyear_instofnatordinal_aux_1_closed_4 "Std.Time.Week.OfYear.instOfNatOrdinal._aux_1._closed_4" = {
        let x_1 = c_l_std_time_week_ofyear_instofnatordinal_aux_1_closed_0();
        let v7914_x_1 = c_l_std_time_week_ofyear_instofnatordinal_aux_1_closed_0();
        let v7912_x_1 = nat(52);
        let v7913_x_1 = f_lean_nat_to_int(v7912_x_1.clone());
        let v7913_x_2 = c_l_std_time_week_ofyear_instofnatordinal_aux_1_closed_0();
        let v7914_x_2 = f_lean_int_add(&v7913_x_2, &v7913_x_1);
        let x_2 = f_lean_int_sub(&v7914_x_2, &v7914_x_1);
        f_lean_int_add(&x_2, &x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Week.OfYear.instOrdOrdinal", module = "Std.Time.Date.Unit.Week")] pub c_l_std_time_week_ofyear_instordordinal "Std.Time.Week.OfYear.instOrdOrdinal" = { obj(p_l_std_time_week_ofyear_instordordinal_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Week.OfYear.instReprOrdinal", module = "Std.Time.Date.Unit.Week")] pub c_l_std_time_week_ofyear_instreprordinal "Std.Time.Week.OfYear.instReprOrdinal" = { c_l_std_time_week_instreproffset_closed_0() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Week.OfYear.Ordinal.ofNat._auto_1", module = "Std.Time.Date.Unit.Week")] pub c_l_std_time_week_ofyear_ordinal_ofnat_auto_1 "Std.Time.Week.OfYear.Ordinal.ofNat._auto_1" = {
        let v7921_x_1 = c_l_std_time_week_ofyear_ordinal_ofnat_auto_1_closed_5();
        let v7921_x_2 = c_l_std_time_week_ofyear_ordinal_ofnat_auto_1_closed_9();
        let v7921_x_3 = boxed(2);
        let v7922_x_1 = ctor(1, [v7921_x_3.clone(), v7921_x_2.clone(), v7921_x_1.clone()], 0).finish();
        let v7922_x_2 = c_l_std_time_week_ofyear_ordinal_ofnat_auto_1_closed_5();
        let v7923_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v7922_x_2.clone()).push(v7922_x_1.clone()));
        let v7920_x_1 = s("optConfig");
        let v7920_x_2 = c_l_std_time_week_ofyear_ordinal_ofnat_auto_1_closed_2();
        let v7920_x_3 = c_l_std_time_week_ofyear_ordinal_ofnat_auto_1_closed_1();
        let v7920_x_4 = c_l_std_time_week_ofyear_ordinal_ofnat_auto_1_closed_0();
        let v7923_x_2 = f_l_lean_name_mkstr4(v7920_x_4.clone(), v7920_x_3.clone(), v7920_x_2.clone(), v7920_x_1.clone());
        let v7923_x_3 = boxed(2);
        let v7924_x_1 = ctor(1, [v7923_x_3.clone(), v7923_x_2.clone(), v7923_x_1.clone()], 0).finish();
        let v7917_x_1 = c_l_std_time_week_ofyear_ordinal_ofnat_auto_1_closed_10();
        let v7918_x_1 = f_l_lean_mkatom(v7917_x_1.clone());
        let v7918_x_2 = c_l_std_time_week_ofyear_ordinal_ofnat_auto_1_closed_5();
        let v7924_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v7918_x_2.clone()).push(v7918_x_1.clone()));
        let v7925_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v7924_x_2.clone()).push(v7924_x_1.clone()));
        let v7916_x_1 = c_l_std_time_week_ofyear_ordinal_ofnat_auto_1_closed_10();
        let v7916_x_2 = c_l_std_time_week_ofyear_ordinal_ofnat_auto_1_closed_2();
        let v7916_x_3 = c_l_std_time_week_ofyear_ordinal_ofnat_auto_1_closed_1();
        let v7916_x_4 = c_l_std_time_week_ofyear_ordinal_ofnat_auto_1_closed_0();
        let v7925_x_2 = f_l_lean_name_mkstr4(v7916_x_4.clone(), v7916_x_3.clone(), v7916_x_2.clone(), v7916_x_1.clone());
        let v7925_x_3 = boxed(2);
        let v7926_x_1 = ctor(1, [v7925_x_3.clone(), v7925_x_2.clone(), v7925_x_1.clone()], 0).finish();
        let v7926_x_2 = c_l_std_time_week_ofyear_ordinal_ofnat_auto_1_closed_5();
        let v7927_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v7926_x_2.clone()).push(v7926_x_1.clone()));
        let v7927_x_2 = c_l_std_time_week_ofyear_ordinal_ofnat_auto_1_closed_9();
        let v7927_x_3 = boxed(2);
        let v7928_x_1 = ctor(1, [v7927_x_3.clone(), v7927_x_2.clone(), v7927_x_1.clone()], 0).finish();
        let v7928_x_2 = c_l_std_time_week_ofyear_ordinal_ofnat_auto_1_closed_5();
        let v7929_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v7928_x_2.clone()).push(v7928_x_1.clone()));
        let v7935_x_1 = s("tacticSeq1Indented");
        let v7935_x_2 = c_l_std_time_week_ofyear_ordinal_ofnat_auto_1_closed_2();
        let v7935_x_3 = c_l_std_time_week_ofyear_ordinal_ofnat_auto_1_closed_1();
        let v7935_x_4 = c_l_std_time_week_ofyear_ordinal_ofnat_auto_1_closed_0();
        let v7929_x_2 = f_l_lean_name_mkstr4(v7935_x_4.clone(), v7935_x_3.clone(), v7935_x_2.clone(), v7935_x_1.clone());
        let v7929_x_3 = boxed(2);
        let v7930_x_1 = ctor(1, [v7929_x_3.clone(), v7929_x_2.clone(), v7929_x_1.clone()], 0).finish();
        let v7930_x_2 = c_l_std_time_week_ofyear_ordinal_ofnat_auto_1_closed_5();
        let v7931_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v7930_x_2.clone()).push(v7930_x_1.clone()));
        let v7933_x_1 = s("tacticSeq");
        let v7933_x_2 = c_l_std_time_week_ofyear_ordinal_ofnat_auto_1_closed_2();
        let v7933_x_3 = c_l_std_time_week_ofyear_ordinal_ofnat_auto_1_closed_1();
        let v7933_x_4 = c_l_std_time_week_ofyear_ordinal_ofnat_auto_1_closed_0();
        let v7931_x_2 = f_l_lean_name_mkstr4(v7933_x_4.clone(), v7933_x_3.clone(), v7933_x_2.clone(), v7933_x_1.clone());
        let v7931_x_3 = boxed(2);
        ctor(1, [v7931_x_3.clone(), v7931_x_2.clone(), v7931_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_week_ofyear_ordinal_ofnat_auto_1_closed_0 "Std.Time.Week.OfYear.Ordinal.ofNat._auto_1._closed_0" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_week_ofyear_ordinal_ofnat_auto_1_closed_1 "Std.Time.Week.OfYear.Ordinal.ofNat._auto_1._closed_1" = { s("Parser") } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_week_ofyear_ordinal_ofnat_auto_1_closed_10 "Std.Time.Week.OfYear.Ordinal.ofNat._auto_1._closed_10" = { s("decide") } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_week_ofyear_ordinal_ofnat_auto_1_closed_2 "Std.Time.Week.OfYear.Ordinal.ofNat._auto_1._closed_2" = { s("Tactic") } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_week_ofyear_ordinal_ofnat_auto_1_closed_5 "Std.Time.Week.OfYear.Ordinal.ofNat._auto_1._closed_5" = {
        let _x_1 = nat(0);
        obj(lean_obj::LArray::<lean_obj::Obj>::new())
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_week_ofyear_ordinal_ofnat_auto_1_closed_9 "Std.Time.Week.OfYear.Ordinal.ofNat._auto_1._closed_9" = { let x_1 = s("null"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Year.instAddOffset", module = "Std.Time.Date.Unit.Year")] pub c_l_std_time_year_instaddoffset "Std.Time.Year.instAddOffset" = { obj(p_l_int_add_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Year.instInhabitedOffset", module = "Std.Time.Date.Unit.Year")] pub c_l_std_time_year_instinhabitedoffset "Std.Time.Year.instInhabitedOffset" = { c_l_std_time_year_instreproffset_aux_1_closed_0() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Year.instInhabitedOffset._aux_1", module = "Std.Time.Date.Unit.Year")] pub c_l_std_time_year_instinhabitedoffset_aux_1 "Std.Time.Year.instInhabitedOffset._aux_1" = { c_l_std_time_year_instreproffset_aux_1_closed_0() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Year.instLEOffset", module = "Std.Time.Date.Unit.Year")] pub c_l_std_time_year_instleoffset "Std.Time.Year.instLEOffset" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Year.instLTOffset", module = "Std.Time.Date.Unit.Year")] pub c_l_std_time_year_instltoffset "Std.Time.Year.instLTOffset" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Year.instNegOffset", module = "Std.Time.Date.Unit.Year")] pub c_l_std_time_year_instnegoffset "Std.Time.Year.instNegOffset" = { obj(p_l_int_neg_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Year.instOrdOffset", module = "Std.Time.Date.Unit.Year")] pub c_l_std_time_year_instordoffset "Std.Time.Year.instOrdOffset" = { obj(p_l_std_time_year_instordoffset_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Year.instReprOffset", module = "Std.Time.Date.Unit.Year")] pub c_l_std_time_year_instreproffset "Std.Time.Year.instReprOffset" = { obj(p_l_std_time_year_instreproffset_lam_0_boxed_0()) } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_year_instreproffset_aux_1_closed_0 "Std.Time.Year.instReprOffset._aux_1._closed_0" = { let x_1 = nat(0); f_lean_nat_to_int(x_1.clone()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Year.instSubOffset", module = "Std.Time.Date.Unit.Year")] pub c_l_std_time_year_instsuboffset "Std.Time.Year.instSubOffset" = { obj(p_l_int_sub_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Year.instToStringEra", module = "Std.Time.Date.Unit.Year")] pub c_l_std_time_year_insttostringera "Std.Time.Year.instToStringEra" = { obj(p_l_std_time_year_insttostringera_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Year.instToStringOffset", module = "Std.Time.Date.Unit.Year")] pub c_l_std_time_year_insttostringoffset "Std.Time.Year.instToStringOffset" = { obj(p_l_int_repr_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Day.instHDivOffsetInt", module = "Std.Time.Date.Unit.Day")] pub c_l_std_time_day_insthdivoffsetint "Std.Time.Day.instHDivOffsetInt" = { obj(p_l_std_time_day_insthdivoffsetint_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Day.instHDivOffsetNat", module = "Std.Time.Date.Unit.Day")] pub c_l_std_time_day_insthdivoffsetnat "Std.Time.Day.instHDivOffsetNat" = { obj(p_l_std_time_day_insthdivoffsetnat_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Day.instHMulIntOffset", module = "Std.Time.Date.Unit.Day")] pub c_l_std_time_day_insthmulintoffset "Std.Time.Day.instHMulIntOffset" = { obj(p_l_std_time_day_insthmulintoffset_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Day.instHMulNatOffset", module = "Std.Time.Date.Unit.Day")] pub c_l_std_time_day_insthmulnatoffset "Std.Time.Day.instHMulNatOffset" = { obj(p_l_std_time_day_insthmulnatoffset_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Day.instHMulOffsetInt", module = "Std.Time.Date.Unit.Day")] pub c_l_std_time_day_insthmuloffsetint "Std.Time.Day.instHMulOffsetInt" = { obj(p_l_std_time_day_insthmuloffsetint_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Day.instHMulOffsetNat", module = "Std.Time.Date.Unit.Day")] pub c_l_std_time_day_insthmuloffsetnat "Std.Time.Day.instHMulOffsetNat" = { obj(p_l_std_time_day_insthmuloffsetnat_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Week.instHDivOffsetInt", module = "Std.Time.Date.Unit.Week")] pub c_l_std_time_week_insthdivoffsetint "Std.Time.Week.instHDivOffsetInt" = { obj(p_l_std_time_week_insthdivoffsetint_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Week.instHDivOffsetNat", module = "Std.Time.Date.Unit.Week")] pub c_l_std_time_week_insthdivoffsetnat "Std.Time.Week.instHDivOffsetNat" = { obj(p_l_std_time_week_insthdivoffsetnat_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Week.instHMulIntOffset", module = "Std.Time.Date.Unit.Week")] pub c_l_std_time_week_insthmulintoffset "Std.Time.Week.instHMulIntOffset" = { obj(p_l_std_time_week_insthmulintoffset_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Week.instHMulNatOffset", module = "Std.Time.Date.Unit.Week")] pub c_l_std_time_week_insthmulnatoffset "Std.Time.Week.instHMulNatOffset" = { obj(p_l_std_time_week_insthmulnatoffset_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Week.instHMulOffsetInt", module = "Std.Time.Date.Unit.Week")] pub c_l_std_time_week_insthmuloffsetint "Std.Time.Week.instHMulOffsetInt" = { obj(p_l_std_time_week_insthmuloffsetint_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Week.instHMulOffsetNat", module = "Std.Time.Date.Unit.Week")] pub c_l_std_time_week_insthmuloffsetnat "Std.Time.Week.instHMulOffsetNat" = { obj(p_l_std_time_week_insthmuloffsetnat_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Hour.instHDivOffsetInt", module = "Std.Time.Time.Unit.Hour")] pub c_l_std_time_hour_insthdivoffsetint "Std.Time.Hour.instHDivOffsetInt" = { obj(p_l_std_time_hour_insthdivoffsetint_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Hour.instHDivOffsetNat", module = "Std.Time.Time.Unit.Hour")] pub c_l_std_time_hour_insthdivoffsetnat "Std.Time.Hour.instHDivOffsetNat" = { obj(p_l_std_time_hour_insthdivoffsetnat_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Hour.instHMulIntOffset", module = "Std.Time.Time.Unit.Hour")] pub c_l_std_time_hour_insthmulintoffset "Std.Time.Hour.instHMulIntOffset" = { obj(p_l_std_time_hour_insthmulintoffset_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Hour.instHMulNatOffset", module = "Std.Time.Time.Unit.Hour")] pub c_l_std_time_hour_insthmulnatoffset "Std.Time.Hour.instHMulNatOffset" = { obj(p_l_std_time_hour_insthmulnatoffset_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Hour.instHMulOffsetInt", module = "Std.Time.Time.Unit.Hour")] pub c_l_std_time_hour_insthmuloffsetint "Std.Time.Hour.instHMulOffsetInt" = { obj(p_l_std_time_hour_insthmuloffsetint_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Hour.instHMulOffsetNat", module = "Std.Time.Time.Unit.Hour")] pub c_l_std_time_hour_insthmuloffsetnat "Std.Time.Hour.instHMulOffsetNat" = { obj(p_l_std_time_hour_insthmuloffsetnat_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Millisecond.instHDivOffsetInt", module = "Std.Time.Time.Unit.Millisecond")] pub c_l_std_time_millisecond_insthdivoffsetint "Std.Time.Millisecond.instHDivOffsetInt" = { obj(p_l_std_time_millisecond_insthdivoffsetint_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Millisecond.instHDivOffsetNat", module = "Std.Time.Time.Unit.Millisecond")] pub c_l_std_time_millisecond_insthdivoffsetnat "Std.Time.Millisecond.instHDivOffsetNat" = { obj(p_l_std_time_millisecond_insthdivoffsetnat_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Millisecond.instHMulIntOffset", module = "Std.Time.Time.Unit.Millisecond")] pub c_l_std_time_millisecond_insthmulintoffset "Std.Time.Millisecond.instHMulIntOffset" = { obj(p_l_std_time_millisecond_insthmulintoffset_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Millisecond.instHMulNatOffset", module = "Std.Time.Time.Unit.Millisecond")] pub c_l_std_time_millisecond_insthmulnatoffset "Std.Time.Millisecond.instHMulNatOffset" = { obj(p_l_std_time_millisecond_insthmulnatoffset_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Millisecond.instHMulOffsetInt", module = "Std.Time.Time.Unit.Millisecond")] pub c_l_std_time_millisecond_insthmuloffsetint "Std.Time.Millisecond.instHMulOffsetInt" = { obj(p_l_std_time_millisecond_insthmuloffsetint_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Millisecond.instHMulOffsetNat", module = "Std.Time.Time.Unit.Millisecond")] pub c_l_std_time_millisecond_insthmuloffsetnat "Std.Time.Millisecond.instHMulOffsetNat" = { obj(p_l_std_time_millisecond_insthmuloffsetnat_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Minute.instHDivOffsetInt", module = "Std.Time.Time.Unit.Minute")] pub c_l_std_time_minute_insthdivoffsetint "Std.Time.Minute.instHDivOffsetInt" = { obj(p_l_std_time_minute_insthdivoffsetint_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Minute.instHDivOffsetNat", module = "Std.Time.Time.Unit.Minute")] pub c_l_std_time_minute_insthdivoffsetnat "Std.Time.Minute.instHDivOffsetNat" = { obj(p_l_std_time_minute_insthdivoffsetnat_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Minute.instHMulIntOffset", module = "Std.Time.Time.Unit.Minute")] pub c_l_std_time_minute_insthmulintoffset "Std.Time.Minute.instHMulIntOffset" = { obj(p_l_std_time_minute_insthmulintoffset_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Minute.instHMulNatOffset", module = "Std.Time.Time.Unit.Minute")] pub c_l_std_time_minute_insthmulnatoffset "Std.Time.Minute.instHMulNatOffset" = { obj(p_l_std_time_minute_insthmulnatoffset_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Minute.instHMulOffsetInt", module = "Std.Time.Time.Unit.Minute")] pub c_l_std_time_minute_insthmuloffsetint "Std.Time.Minute.instHMulOffsetInt" = { obj(p_l_std_time_minute_insthmuloffsetint_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Minute.instHMulOffsetNat", module = "Std.Time.Time.Unit.Minute")] pub c_l_std_time_minute_insthmuloffsetnat "Std.Time.Minute.instHMulOffsetNat" = { obj(p_l_std_time_minute_insthmuloffsetnat_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Nanosecond.instHDivOffsetInt", module = "Std.Time.Time.Unit.Nanosecond")] pub c_l_std_time_nanosecond_insthdivoffsetint "Std.Time.Nanosecond.instHDivOffsetInt" = { obj(p_l_std_time_nanosecond_insthdivoffsetint_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Nanosecond.instHDivOffsetNat", module = "Std.Time.Time.Unit.Nanosecond")] pub c_l_std_time_nanosecond_insthdivoffsetnat "Std.Time.Nanosecond.instHDivOffsetNat" = { obj(p_l_std_time_nanosecond_insthdivoffsetnat_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Nanosecond.instHMulIntOffset", module = "Std.Time.Time.Unit.Nanosecond")] pub c_l_std_time_nanosecond_insthmulintoffset "Std.Time.Nanosecond.instHMulIntOffset" = { obj(p_l_std_time_nanosecond_insthmulintoffset_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Nanosecond.instHMulNatOffset", module = "Std.Time.Time.Unit.Nanosecond")] pub c_l_std_time_nanosecond_insthmulnatoffset "Std.Time.Nanosecond.instHMulNatOffset" = { obj(p_l_std_time_nanosecond_insthmulnatoffset_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Nanosecond.instHMulOffsetInt", module = "Std.Time.Time.Unit.Nanosecond")] pub c_l_std_time_nanosecond_insthmuloffsetint "Std.Time.Nanosecond.instHMulOffsetInt" = { obj(p_l_std_time_nanosecond_insthmuloffsetint_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Nanosecond.instHMulOffsetNat", module = "Std.Time.Time.Unit.Nanosecond")] pub c_l_std_time_nanosecond_insthmuloffsetnat "Std.Time.Nanosecond.instHMulOffsetNat" = { obj(p_l_std_time_nanosecond_insthmuloffsetnat_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Second.instHDivOffsetInt", module = "Std.Time.Time.Unit.Second")] pub c_l_std_time_second_insthdivoffsetint "Std.Time.Second.instHDivOffsetInt" = { obj(p_l_std_time_second_insthdivoffsetint_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Second.instHDivOffsetNat", module = "Std.Time.Time.Unit.Second")] pub c_l_std_time_second_insthdivoffsetnat "Std.Time.Second.instHDivOffsetNat" = { obj(p_l_std_time_second_insthdivoffsetnat_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Second.instHMulIntOffset", module = "Std.Time.Time.Unit.Second")] pub c_l_std_time_second_insthmulintoffset "Std.Time.Second.instHMulIntOffset" = { obj(p_l_std_time_second_insthmulintoffset_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Second.instHMulNatOffset", module = "Std.Time.Time.Unit.Second")] pub c_l_std_time_second_insthmulnatoffset "Std.Time.Second.instHMulNatOffset" = { obj(p_l_std_time_second_insthmulnatoffset_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Second.instHMulOffsetInt", module = "Std.Time.Time.Unit.Second")] pub c_l_std_time_second_insthmuloffsetint "Std.Time.Second.instHMulOffsetInt" = { obj(p_l_std_time_second_insthmuloffsetint_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Second.instHMulOffsetNat", module = "Std.Time.Time.Unit.Second")] pub c_l_std_time_second_insthmuloffsetnat "Std.Time.Second.instHMulOffsetNat" = { obj(p_l_std_time_second_insthmuloffsetnat_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Duration.instHDivInt", module = "Std.Time.Duration")] pub c_l_std_time_duration_insthdivint "Std.Time.Duration.instHDivInt" = { obj(p_l_std_time_duration_insthdivint_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Duration.instHDivNat", module = "Std.Time.Duration")] pub c_l_std_time_duration_insthdivnat "Std.Time.Duration.instHDivNat" = { obj(p_l_std_time_duration_insthdivnat_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Duration.instHMulNat", module = "Std.Time.Duration")] pub c_l_std_time_duration_insthmulnat "Std.Time.Duration.instHMulNat" = { obj(p_l_std_time_duration_insthmulnat_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.Duration.instHMulNat_1", module = "Std.Time.Duration")] pub c_l_std_time_duration_insthmulnat_1 "Std.Time.Duration.instHMulNat_1" = { obj(p_l_std_time_duration_insthmulnat_1_lam_0_boxed_0()) } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "instances/derived.rs"]
pub mod derived;
