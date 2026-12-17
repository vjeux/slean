//! Std.Time's units and offsets (src/Std/Time/Internal/UnitVal.lean, Date/Unit/*.lean,
//! Time/Unit/*.lean, Date/Basic.lean, DateTime/Timestamp.lean, DateTime/WallTime.lean and
//! Date/PlainDate.lean): an offset is a `UnitVal`, an `Int` at run time; an ordinal is a bounded
//! `Int`.

use lean_obj::closure::Closure;
use lean_obj::{Int, LString, Nat, Obj, Value as _};
use lean_types::init::data::rat::basic::Rat;
use lean_types::init::data::to_string::basic::ToString;
use lean_types::init::prelude::OfNat;
use lean_types::lean_std::time::date::unit::weekday::Weekday;
use lean_types::lean_std::time::internal::unit_val::UnitVal;

/// `Int.repr` of an offset's value.
fn repr(x: &Obj) -> LString {
    LString::new(&Int::cast_ref(x).to_string())
}

/// `Std.Time.Day.instToStringOffset._aux_1`: `toString` of a day offset, `Int.repr` of its value.
#[lean_obj::lean_export("Std.Time.Day.instToStringOffset._aux_1", boxed)]
pub fn day_offset_to_string(x: &UnitVal) -> LString {
    repr(x.as_obj())
}

/// `Std.Time.Week.instToStringOffset._aux_1`.
#[lean_obj::lean_export("Std.Time.Week.instToStringOffset._aux_1", boxed)]
pub fn week_offset_to_string(x: &UnitVal) -> LString {
    repr(x.as_obj())
}

/// `Std.Time.Month.instToStringOffset._aux_1`.
#[lean_obj::lean_export("Std.Time.Month.instToStringOffset._aux_1", boxed)]
pub fn month_offset_to_string(x: &Int) -> LString {
    repr(x.as_obj())
}

/// `Std.Time.Year.instToStringOffset._aux_1`.
#[lean_obj::lean_export("Std.Time.Year.instToStringOffset._aux_1", boxed)]
pub fn year_offset_to_string(x: &Int) -> LString {
    repr(x.as_obj())
}

/// `Std.Time.Hour.instToStringOffset._aux_1`.
#[lean_obj::lean_export("Std.Time.Hour.instToStringOffset._aux_1", boxed)]
pub fn hour_offset_to_string(x: &UnitVal) -> LString {
    repr(x.as_obj())
}

/// `Std.Time.Minute.instToStringOffset._aux_1`.
#[lean_obj::lean_export("Std.Time.Minute.instToStringOffset._aux_1", boxed)]
pub fn minute_offset_to_string(x: &UnitVal) -> LString {
    repr(x.as_obj())
}

/// `Std.Time.Millisecond.instToStringOffset._aux_1`.
#[lean_obj::lean_export("Std.Time.Millisecond.instToStringOffset._aux_1", boxed)]
pub fn millisecond_offset_to_string(x: &UnitVal) -> LString {
    repr(x.as_obj())
}

/// `Std.Time.Nanosecond.instToStringOffset._aux_1`.
#[lean_obj::lean_export("Std.Time.Nanosecond.instToStringOffset._aux_1", boxed)]
pub fn nanosecond_offset_to_string(x: &UnitVal) -> LString {
    repr(x.as_obj())
}

/// `Std.Time.Second.instOfNatOrdinal` (`OfNat (Second.Ordinal leap) n`): `n` wrapped into
/// `0 … 59` (`Bounded.LE.ofNatWrapping`), with or without a leap second: the leap ordinal only
/// widens that instance's bound (`expandTop`).
#[lean_obj::lean_export("Std.Time.Second.instOfNatOrdinal", boxed)]
pub fn second_of_nat_ordinal(_leap: bool, n: Nat) -> OfNat<Obj> {
    let m = Nat::from_u64(60);
    OfNat::from_obj(n.modulo(&m).to_int().into_obj())
}

lean_obj::import! {
    /// `Int.repr`'s boxed entry, as a closure.
    pap fn int_repr_pap() -> Closure = "l_Int_repr___boxed" / 1;
}

/// `Std.Time.Second.instToStringOrdinal` (`ToString (Second.Ordinal leap)`): `Int.repr` of the
/// value, a closure over its compiled entry as compiled code builds it.
#[lean_obj::lean_export(
    "Std.Time.Second.instToStringOrdinal",
    boxed,
    red_arg(void),
    red_arg_boxed
)]
pub fn second_to_string_ordinal(_leap: bool) -> ToString<Obj> {
    ToString::from_obj(int_repr_pap().into_obj())
}

/// `Std.Time.Month.Ordinal.days leap month`: the days in `month` (1 … 12): 29 in February of a
/// leap year.
#[lean_obj::lean_export("Std.Time.Month.Ordinal.days", boxed)]
pub fn month_ordinal_days(leap: bool, month: &Obj) -> Obj {
    const DAYS: [i64; 12] = [31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31];
    let m = Int::cast_ref(month).to_i64().unwrap_or(0);
    let d = match m {
        2 if leap => 29,
        1..=12 => DAYS[(m - 1) as usize],
        // `Array.getInternal` outside the bounds a `Month.Ordinal` proves: not reachable
        _ => 0,
    };
    Int::from_i64(d).into_obj()
}

/// `Std.Time.instHSubOffsetOffset_9`'s function (`Millisecond.Offset - Hour.Offset`): the hours
/// in milliseconds subtracted.
#[lean_obj::lean_export("Std.Time.instHSubOffsetOffset_9._lam_0", boxed)]
pub fn millisecond_sub_hour(ms: &Obj, hours: &Obj) -> Obj {
    let h = Int::cast_ref(hours).mul(&Int::from_i64(3_600_000));
    Int::cast_ref(ms).sub(&h).into_obj()
}

/// `Std.Time.instToStringTimestamp`'s function: `Int.repr` of the timestamp's seconds.
#[lean_obj::lean_export("Std.Time.instToStringTimestamp._lam_0", boxed)]
pub fn timestamp_to_string(t: &Obj) -> Obj {
    repr(first_field(t)).into_obj()
}

/// `Std.Time.instToStringWallTime`'s function: `Int.repr` of the wall time's seconds.
#[lean_obj::lean_export("Std.Time.instToStringWallTime._lam_0", boxed)]
pub fn wall_time_to_string(t: &Obj) -> Obj {
    repr(first_field(t)).into_obj()
}

/// A structure's first field (a `Duration`'s seconds).
fn first_field(o: &Obj) -> &Obj {
    o.ctor().expect("a structure").field(0)
}

/// `Std.Time.Internal.instInhabitedUnitVal.default` (derived `Inhabited`): the offset 0.
pub fn unit_val_default(_ratio: &Rat) -> UnitVal {
    UnitVal::from_obj(Int::from_i64(0).into_obj())
}

/// `localizedDayOfWeek weekday firstDay` (private): `(weekday.toOrdinal - firstDay.toOrdinal)
/// emod 7`, the weekday counted from `firstDay` (0 … 6); `Weekday` is an enumeration from Monday.
#[lean_obj::lean_export("_private.Std.Time.Date.PlainDate.0.Std.Time.PlainDate.localizedDayOfWeek", boxed, repr(x0 = u8, x1 = u8))]
pub fn localized_day_of_week(weekday: Weekday, first_day: Weekday) -> Obj {
    let (w, f) = (i64::from(weekday as u8), i64::from(first_day as u8));
    Int::from_i64((w - f).rem_euclid(7)).into_obj()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 002 FR29: the units' arithmetic as Std.Time computes it.
    fn s(o: &Obj) -> String {
        Int::cast_ref(o).to_string()
    }

    #[test]
    fn units_compute_as_std_time() {
        assert_eq!(
            s(&localized_day_of_week(Weekday::Monday, Weekday::Sunday)),
            "1"
        );
        assert_eq!(
            s(&localized_day_of_week(Weekday::Sunday, Weekday::Monday)),
            "6"
        );
        let feb = Int::from_i64(2).into_obj();
        assert_eq!(s(&month_ordinal_days(true, &feb)), "29");
        assert_eq!(s(&month_ordinal_days(false, &feb)), "28");
        let dec = Int::from_i64(12).into_obj();
        assert_eq!(s(&month_ordinal_days(false, &dec)), "31");
        let ms = Int::from_i64(5).into_obj();
        let h = Int::from_i64(-2).into_obj();
        assert_eq!(s(&millisecond_sub_hour(&ms, &h)), "7200005");
        let sixty_one = Nat::from_u64(61);
        assert_eq!(
            s(second_of_nat_ordinal(false, sixty_one.clone()).as_obj()),
            "1"
        );
        assert_eq!(s(second_of_nat_ordinal(true, sixty_one).as_obj()), "1");
    }
}
