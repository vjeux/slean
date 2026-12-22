//! `Std.Time.Duration` (src/Std/Time/Duration.lean): a duration is its seconds (a `Second.Offset`)
//! and its nanoseconds (a `Nanosecond.Span`, of the seconds' sign), both `Int`s at run time.

use super::exact::Exact;
use lean_obj::{Int, Obj, Value as _};
use lean_types::lean_std::time::duration::{Duration, DurationApi as _};
use lean_types::lean_std::time::internal::unit_val::UnitVal;

/// Nanoseconds in a second.
pub(crate) const BILLION: i64 = 1_000_000_000;

/// `ofNanoseconds`: `n.tdiv 1000000000` seconds and `n.tmod 1000000000` nanoseconds
/// (`Bounded.LE.byMod`), both of `n`'s sign.
pub(crate) fn of_nanos(n: &Exact) -> Duration {
    Duration::mk(
        UnitVal::from_obj(n.tdiv(BILLION).into_obj()),
        Int::from_i64(n.tmod(BILLION)).into_obj(),
    )
}

/// `Duration.toNanoseconds d`: `second * 1000000000 + nano` (`d`: a duration, or the timestamp or
/// wall time that is one).
pub(crate) fn to_nanos(d: &Obj) -> Exact {
    let c = d.ctor().expect("a Duration");
    Exact::of(c.field(0)) * BILLION + Exact::of(c.field(1))
}

/// `Std.Time.Duration.ofNanoseconds s`.
#[lean_obj::lean_export("Std.Time.Duration.ofNanoseconds", boxed)]
pub fn of_nanoseconds(s: &UnitVal) -> Duration {
    of_nanos(&Exact::of(s.as_obj()))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 002 FR29: `Duration.ofNanoseconds` truncates toward zero (`tdiv`, `tmod`).
    #[test]
    fn durations_split_nanoseconds() {
        let split = |n: i64| {
            let d = of_nanoseconds(&UnitVal::from_obj(Int::from_i64(n).into_obj()));
            let c = d.as_obj().ctor().unwrap();
            (
                Int::cast_ref(c.field(0)).to_i64().unwrap(),
                Int::cast_ref(c.field(1)).to_i64().unwrap(),
            )
        };
        assert_eq!(split(1_500_000_000), (1, 500_000_000));
        assert_eq!(split(-1_500_000_000), (-1, -500_000_000));
        assert_eq!(split(-5), (0, -5));
    }
}
