//! The runtime of lean-derive's derived instances in slean-init's modules (spec 002 FR17, FR29):
//! slean-data's (`slean_lean::data::derive_rt`) without its JSON part, since slean-init depends on no crate
//! that calls Init or Std and no Init or Std type derives `ToJson` or `FromJson` (their class
//! lives in Lean.Data.Json).

use lean_obj::{LString, Nat};
use lean_types::init::prelude::Name;

/// The operations of Lean's implementation that derived instances call.
pub struct Rt;

impl lean_types::derive::ReprRt for Rt {
    fn name_repr(n: &Name, prec: u64) -> lean_types::init::data::format::basic::Format {
        crate::core_data::init::meta::defs::name_repr_prec(n.clone(), &Nat::from_u64(prec))
    }
    fn inst(decl: &'static str) -> lean_obj::Obj {
        repr_inst(decl)
    }
}

/// A derived `fromJson?`'s result as Lean's `Except String α` (the generated code's import; no
/// Init or Std instance calls it).
pub fn except<T: lean_obj::Value>(
    r: Result<T, LString>,
) -> lean_types::init::prelude::Except<LString, T> {
    use lean_types::init::prelude::{Except, ExceptApi};
    match r {
        Ok(x) => Except::ok(x),
        Err(e) => Except::error(e),
    }
}

/// spec 002 FR17: the instance objects this crate's derived `Repr`s take for fields (`ReprRt::inst`).
pub fn repr_inst(decl: &str) -> lean_obj::Obj {
    match decl {
        "Std.Time.Day.instReprOrdinal" => lean_obj::Value::into_obj(
        crate::system::lean_std::time::instances::lean_consts::c_l_std_time_day_instreprordinal()),
        "Std.Time.Hour.instReprOrdinal" => lean_obj::Value::into_obj(
        crate::system::lean_std::time::instances::lean_consts::c_l_std_time_hour_instreprordinal()),
        "Std.Time.Internal.Bounded.instRepr int:0 int:365" => lean_obj::Value::into_obj(
        crate::system::lean_std::time::instances::bounded_inst_repr(&lean_obj::Int::from_i64(0), &lean_obj::Int::from_i64(
        365))),
        "Std.Time.Internal.Bounded.instRepr int:1 int:365" => lean_obj::Value::into_obj(
        crate::system::lean_std::time::instances::bounded_inst_repr(&lean_obj::Int::from_i64(1), &lean_obj::Int::from_i64(
        365))),
        "Std.Time.Minute.instReprOrdinal" => lean_obj::Value::into_obj(
        crate::system::lean_std::time::instances::lean_consts::c_l_std_time_minute_instreprordinal()),
        "Std.Time.Month.instReprOrdinal" => lean_obj::Value::into_obj(
        crate::system::lean_std::time::instances::lean_consts::c_l_std_time_month_instreprordinal()),
        "Std.Time.Nanosecond.instReprOrdinal" => lean_obj::Value::into_obj(
        crate::system::lean_std::time::instances::lean_consts::c_l_std_time_nanosecond_instreprordinal()),
        "Std.Time.Nanosecond.instReprSpan" => lean_obj::Value::into_obj(
        crate::system::lean_std::time::instances::lean_consts::c_l_std_time_nanosecond_instreprspan()),
        "Std.Time.Second.instReprOffset" => lean_obj::Value::into_obj(
        crate::system::lean_std::time::instances::lean_consts::c_l_std_time_second_instreproffset()),
        "Std.Time.Second.instReprOrdinal true" => lean_obj::Value::into_obj(
        crate::system::lean_std::time::instances::second_inst_repr_ordinal(true)),
        "Std.Time.Week.Aligned.instReprOrdinal" => lean_obj::Value::into_obj(
        crate::system::lean_std::time::instances::lean_consts::c_l_std_time_week_aligned_instreprordinal()),
        "Std.Time.Weekday.instReprOrdinal" => lean_obj::Value::into_obj(
        crate::system::lean_std::time::calendar::lean_consts::c_l_std_time_weekday_instreprordinal()),
        "Std.Time.instReprDuration_1" => lean_obj::Value::into_obj(
        crate::system::lean_std::time::calendar::lean_consts::c_l_std_time_instreprduration_1()),
        _ => panic!("no instance object {decl} (abi-gen --safe)"),
    }
}
