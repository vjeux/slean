//! The runtime of lean-derive's derived instances in slean-init's modules (spec 002 FR17, FR29):
//! slean-data's (`slean_lean::data::derive_rt`) without its JSON part, since slean-init depends on no crate
//! that calls Init or Std and no Init or Std type derives `ToJson` or `FromJson` (their class
//! lives in Lean.Data.Json).

use lean_obj::{LString, Nat};
use lean_types::derive::ReprInst;
use lean_types::init::prelude::Name;

/// The operations of Lean's implementation that derived instances call.
pub struct Rt;

impl lean_types::derive::ReprRt for Rt {
    fn name_repr(n: &Name, prec: u64) -> lean_types::init::data::format::basic::Format {
        crate::core_data::init::meta::defs::name_repr_prec(n.clone(), &Nat::from_u64(prec))
    }
    fn inst(decl: ReprInst) -> lean_obj::Obj {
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

/// spec 002 FR17: the instance objects derived `Repr`s take for fields (`ReprRt::inst`).
pub fn repr_inst(decl: ReprInst) -> lean_obj::Obj {
    match decl {
        ReprInst::Std_Time_Day_instReprOrdinal => lean_obj::Value::into_obj(
        crate::system::lean_std::time::instances::lean_consts::c_l_std_time_day_instreprordinal()),
        ReprInst::Std_Time_Hour_instReprOrdinal => lean_obj::Value::into_obj(
        crate::system::lean_std::time::instances::lean_consts::c_l_std_time_hour_instreprordinal()),
        ReprInst::Std_Time_Internal_Bounded_instRepr_int_0_int_365 => lean_obj::Value::into_obj(
        crate::system::lean_std::time::instances::bounded_inst_repr(&lean_obj::Int::from_i64(0), &lean_obj::Int::from_i64(
        365))),
        ReprInst::Std_Time_Internal_Bounded_instRepr_int_1_int_365 => lean_obj::Value::into_obj(
        crate::system::lean_std::time::instances::bounded_inst_repr(&lean_obj::Int::from_i64(1), &lean_obj::Int::from_i64(
        365))),
        ReprInst::Std_Time_Minute_instReprOrdinal => lean_obj::Value::into_obj(
        crate::system::lean_std::time::instances::lean_consts::c_l_std_time_minute_instreprordinal()),
        ReprInst::Std_Time_Month_instReprOrdinal => lean_obj::Value::into_obj(
        crate::system::lean_std::time::instances::lean_consts::c_l_std_time_month_instreprordinal()),
        ReprInst::Std_Time_Nanosecond_instReprOrdinal => lean_obj::Value::into_obj(
        crate::system::lean_std::time::instances::lean_consts::c_l_std_time_nanosecond_instreprordinal()),
        ReprInst::Std_Time_Nanosecond_instReprSpan => lean_obj::Value::into_obj(
        crate::system::lean_std::time::instances::lean_consts::c_l_std_time_nanosecond_instreprspan()),
        ReprInst::Std_Time_Second_instReprOffset => lean_obj::Value::into_obj(
        crate::system::lean_std::time::instances::lean_consts::c_l_std_time_second_instreproffset()),
        ReprInst::Std_Time_Second_instReprOrdinal_true => lean_obj::Value::into_obj(
        crate::system::lean_std::time::instances::second_inst_repr_ordinal(true)),
        ReprInst::Std_Time_Week_Aligned_instReprOrdinal => lean_obj::Value::into_obj(
        crate::system::lean_std::time::instances::lean_consts::c_l_std_time_week_aligned_instreprordinal()),
        ReprInst::Std_Time_Weekday_instReprOrdinal => lean_obj::Value::into_obj(
        crate::system::lean_std::time::calendar::lean_consts::c_l_std_time_weekday_instreprordinal()),
        ReprInst::Std_Time_Millisecond_instReprOffset => lean_obj::Value::into_obj(
        crate::system::lean_std::time::instances::lean_consts::c_l_std_time_millisecond_instreproffset()),
        ReprInst::Std_Time_Year_instReprOffset => lean_obj::Value::into_obj(
        crate::system::lean_std::time::instances::lean_consts::c_l_std_time_year_instreproffset()),
        ReprInst::Std_Time_instReprDuration_1 => lean_obj::Value::into_obj(
        crate::system::lean_std::time::calendar::lean_consts::c_l_std_time_instreprduration_1()),
    }
}
