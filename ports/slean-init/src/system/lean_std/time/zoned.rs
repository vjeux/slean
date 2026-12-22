//! Std.Time's zone rules (src/Std/Time/Zoned/ZoneRules.lean, TimeZone.lean and
//! Zoned/Database/Windows.lean).

use super::exact::{Exact, bounded};
use lean_obj::{Int, LArray, LString, Value as _};
use lean_types::lean_std::time::internal::unit_val::UnitVal;
use lean_types::lean_std::time::zoned::recurring_rule::{
    TransitionRule, TransitionRuleApi as _, TransitionSpec, TransitionSpecView,
};
use lean_types::lean_std::time::zoned::time_zone::{Offset, TimeZone, TimeZoneApi as _};
use lean_types::lean_std::time::zoned::zone_rules::{
    LocalTimeType, LocalTimeTypeApi as _, StdWall, UTLocal, ZoneRules, ZoneRulesApi as _,
};
use lean_types::{Option, OptionApi as _};

<<<<<<< branch
fn int(o: &Obj) -> i128 {
    let i = Int::cast_ref(o);
    i.to_i64()
        .map_or_else(|| i.to_string().parse().unwrap_or(0), i128::from)
}

/// `Std.Time.TimeZone.Offset.toIsoString offset colon` (Lean v4.37.0): `±HH:MM`, then `:SS` when the
/// seconds are not zero, the parts separated by colons only when `colon` is set.
pub(crate) fn iso_offset(seconds: i128, colon: bool) -> String {
    let (sign, t) = if seconds >= 0 {
        ("+", seconds)
    } else {
        ("-", -seconds)
    };
    let pad = |v: i128| {
        if v < 10 {
            format!("0{v}")
        } else {
            v.to_string()
        }
    };
    let sep = if colon { ":" } else { "" };
    let hour_minute = format!("{sign}{}{sep}{}", pad(t / 3600), pad(t % 3600 / 60));
    if t % 60 == 0 {
        hour_minute
    } else {
        format!("{hour_minute}{sep}{}", pad(t % 60))
    }
||||||| base
fn int(o: &Obj) -> i128 {
    let i = Int::cast_ref(o);
    i.to_i64()
        .map_or_else(|| i.to_string().parse().unwrap_or(0), i128::from)
}

/// `Std.Time.TimeZone.Offset.toIsoString offset true`: `±HH:MM`.
fn iso_offset(seconds: i128) -> String {
    let (sign, t) = if seconds >= 0 {
        ("+", seconds)
    } else {
        ("-", -seconds)
    };
    let hour = t.div_euclid(3600);
    let minute = (t % 3600).div_euclid(60);
    let pad = |v: i128| {
        if v < 10 {
            format!("0{v}")
        } else {
            v.to_string()
        }
    };
    format!("{sign}{}:{}", pad(hour), pad(minute))
=======
/// `Std.Time.TimeZone.Offset.toIsoString offset true`: `±HH:MM`, the hours of the whole offset.
fn iso_offset(seconds: &Exact) -> String {
    let (neg, t) = seconds.sign_and_magnitude();
    let sign = if neg { "-" } else { "+" };
    format!(
        "{sign}{:0>2}:{:02}",
        t.ediv(3600).to_string(),
        t.emod(3600) / 60
    )
>>>>>>> main
}

/// `transitionUtcSeconds rule year wallOffset` (private): the UTC second of `rule`'s transition in
/// `year`, `(rule.spec.toEpochDay year).toSeconds + rule.time - wallOffset.second`.
#[lean_obj::lean_export(
    "_private.Std.Time.Zoned.ZoneRules.0.Std.Time.TimeZone.RecurringRule.transitionUtcSeconds",
    boxed
)]
pub fn transition_utc_seconds(rule: TransitionRule, year: Int, wall_offset: &Offset) -> UnitVal {
    let day = crate::system::lean_std::time::zoned::transition_spec_to_epoch_day(
        rule.spec().clone(),
        year,
    );
    let secs = Exact::of(day.as_obj()) * 86_400 + Exact::of(rule.time().as_obj())
        - Exact::of(wall_offset.as_obj());
    UnitVal::from_obj(secs.into_obj())
}

/// `Std.Time.TimeZone.ZoneRules.fixedOffsetZone second identifier abbreviation`: no transitions,
/// one standard UT local time type at `second`, named `±HH:MM` when no name is given.
#[lean_obj::lean_export("Std.Time.TimeZone.ZoneRules.fixedOffsetZone")]
pub fn fixed_offset_zone(
    second: UnitVal,
    identifier: Option<LString>,
    abbreviation: Option<LString>,
) -> ZoneRules {
<<<<<<< branch
    let iso = || LString::new(&iso_offset(int(second.as_obj()), true));
||||||| base
    let iso = || LString::new(&iso_offset(int(second.as_obj())));
=======
    let iso = || LString::new(&iso_offset(&Exact::of(second.as_obj())));
>>>>>>> main
    let abbreviation = abbreviation.get().cloned().unwrap_or_else(iso);
    let identifier = identifier.get().cloned().unwrap_or_else(iso);
    let ltt = LocalTimeType::mk(
        Offset::from_obj(second.into_obj()),
        false,
        abbreviation,
        StdWall::Standard,
        UTLocal::Ut,
        identifier,
    );
    ZoneRules::mk(ltt, LArray::new(), Option::none())
}

/// `toLocalTime res` (`Windows.getZoneRules`'s helper): the zone as a wall-clock local time type.
#[lean_obj::lean_export(
    "_private.Std.Time.Zoned.Database.Windows.0.Std.Time.Database.Windows.getZoneRules.toLocalTime",
    boxed
)]
pub fn windows_to_local_time(res: &TimeZone) -> LocalTimeType {
    LocalTimeType::mk(
        res.offset().clone(),
        res.is_dst(),
        res.abbreviation().clone(),
        StdWall::Wall,
        UTLocal::Local,
        res.name().clone(),
    )
}

#[cfg(test)]
mod tests {
    /// spec 002 FR29, spec 036 FR5: `Offset.toIsoString` (v4.37: the seconds when they are not
    /// zero).
    #[test]
    fn offsets_print_as_iso_strings() {
        let iso = |s: i64, colon: bool| {
            super::offset_to_iso_string(
                super::Offset::from_obj(lean_obj::Value::into_obj(super::Int::from_i64(s))),
                colon,
            )
            .as_str()
            .to_string()
        };
        let iso_offset = |s: i64| super::iso_offset(&s.into());
        assert_eq!(iso(-(9 * 3600 + 30 * 60), false), "-0930");
        assert_eq!(iso(14 * 3600, true), "+14:00");
<<<<<<< branch
        assert_eq!(iso(-(5400 + 15), false), "-013015");
        assert_eq!(super::iso_offset(0, true), "+00:00");
        assert_eq!(super::iso_offset(-8 * 3600, true), "-08:00");
        assert_eq!(super::iso_offset(5 * 3600 + 45 * 60, true), "+05:45");
        assert_eq!(super::iso_offset(-(3600 + 1), true), "-01:00:01");
||||||| base
        assert_eq!(super::iso_offset(0), "+00:00");
        assert_eq!(super::iso_offset(-8 * 3600), "-08:00");
        assert_eq!(super::iso_offset(5 * 3600 + 45 * 60), "+05:45");
        assert_eq!(super::iso_offset(-(3600 + 1)), "-01:00");
=======
        assert_eq!(iso_offset(0), "+00:00");
        assert_eq!(iso_offset(-8 * 3600), "-08:00");
        assert_eq!(iso_offset(5 * 3600 + 45 * 60), "+05:45");
        assert_eq!(iso_offset(-(3600 + 1)), "-01:00");
>>>>>>> main
    }
}

/// `Std.Time.TimeZone.Offset.toIsoString offset colon`: `±HH:MM[:SS]`, or `±HHMM[SS]` without the
/// colons.
#[lean_obj::lean_export("Std.Time.TimeZone.Offset.toIsoString", boxed)]
pub fn offset_to_iso_string(offset: Offset, colon: bool) -> LString {
<<<<<<< branch
    LString::new(&iso_offset(int(offset.as_obj()), colon))
||||||| base
    let s = iso_offset(int(offset.as_obj()));
    LString::new(&if colon { s } else { s.replacen(':', "", 1) })
=======
    let s = iso_offset(&Exact::of(offset.as_obj()));
    LString::new(&if colon { s } else { s.replacen(':', "", 1) })
>>>>>>> main
}

/// `Std.Time.TimeZone.TransitionSpec.toEpochDay spec year`: the epoch day of the spec's
/// transition in `year` (`toEpochDayMWD`, `toEpochDayJulian`, `toEpochDayJulian0`).
#[lean_obj::lean_export("Std.Time.TimeZone.TransitionSpec.toEpochDay")]
pub fn transition_spec_to_epoch_day(spec: TransitionSpec, year: Int) -> UnitVal {
    use super::format::{days_in_month, is_leap, to_epoch_day, weekday};
    let y = &Exact::of(year.as_obj());
    let day = match spec.view() {
        TransitionSpecView::Mwd { month, week, day } => {
            let (m, w, d) = (bounded(month), bounded(week), bounded(day));
            if w == 5 {
                // the last `d` of the month: back from its last day to that weekday
                let last = days_in_month(is_leap(y), m);
                let diff = (weekday(y, m, last) - d).rem_euclid(7);
                to_epoch_day(y, m, last) - diff
            } else {
                // the `w`-th `d`: forward from the first day to that weekday, then `w - 1` weeks
                let diff = (d - weekday(y, m, 1)).rem_euclid(7);
                to_epoch_day(y, m, 1) + diff + (w - 1) * 7
            }
        }
        TransitionSpecView::Julian { day } => {
            // `Jn`: Feb 29 never counted, days from 60 on shifted in a leap year
            let n = bounded(day);
            let extra = i64::from(is_leap(y) && n >= 60);
            to_epoch_day(y, 1, 1) + n - 1 + extra
        }
        TransitionSpecView::Julian0 { day } => to_epoch_day(y, 1, 1) + bounded(day),
    };
    UnitVal::from_obj(day.into_obj())
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj, s};
    lean_obj::import! {
        fn f_l_std_time_internal_instinhabitedunitval_default_redarg() -> lean_obj::Obj = "l_Std_Time_Internal_instInhabitedUnitVal_default___redArg";
        fn f_l_std_time_timezone_zonerules_fixedoffsetzone(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::Obj = "l_Std_Time_TimeZone_ZoneRules_fixedOffsetZone";
        fn f_lean_nat_to_int(a0: lean_obj::Obj) -> lean_obj::Obj = "lean_nat_to_int";
        pap fn p_l_compareon_boxed_4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::closure::Closure = "l_compareOn___boxed" / 6;
        pap fn p_l_std_time_second_instordoffset_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_Second_instOrdOffset___aux__1___boxed" / 2;
        pap fn p_l_std_time_timezone_instordoffset_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Time_TimeZone_instOrdOffset___lam__0___boxed" / 1;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instInhabitedTimeZone", module = "Std.Time.Zoned.TimeZone")] pub c_l_std_time_instinhabitedtimezone "Std.Time.instInhabitedTimeZone" = { c_l_std_time_instinhabitedtimezone_default() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.instInhabitedTimeZone.default", module = "Std.Time.Zoned.TimeZone")] pub c_l_std_time_instinhabitedtimezone_default "Std.Time.instInhabitedTimeZone.default" = {
        let v7576_x_1 = 0u8;
        let v7576_x_2 = s("");
        let v7576_x_3 = c_l_std_time_timezone_offset_toisostring_closed_4();
        ctor(0, [v7576_x_3.clone(), v7576_x_2.clone(), v7576_x_2.clone()], 1).u8(0, v7576_x_1).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.TimeZone.GMT", module = "Std.Time.Zoned.TimeZone")] pub c_l_std_time_timezone_gmt "Std.Time.TimeZone.GMT" = {
        let v7852_x_1 = 0u8;
        let v7852_x_2 = s("GMT");
        let v7852_x_3 = s("Greenwich Mean Time");
        let v7852_x_4 = c_l_std_time_timezone_offset_zero();
        ctor(0, [v7852_x_4.clone(), v7852_x_3.clone(), v7852_x_2.clone()], 1).u8(0, v7852_x_1).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.TimeZone.instInhabitedLocalTimeType", module = "Std.Time.Zoned.ZoneRules")] pub c_l_std_time_timezone_instinhabitedlocaltimetype "Std.Time.TimeZone.instInhabitedLocalTimeType" = { c_l_std_time_timezone_instinhabitedlocaltimetype_default() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.TimeZone.instInhabitedLocalTimeType.default", module = "Std.Time.Zoned.ZoneRules")] pub c_l_std_time_timezone_instinhabitedlocaltimetype_default "Std.Time.TimeZone.instInhabitedLocalTimeType.default" = {
        let v7855_x_1 = 0u8;
        let v7855_x_2 = 0u8;
        let v7855_x_3 = s("");
        let v7855_x_4 = 0u8;
        let v7853_x_1 = nat(0);
        let v7855_x_5 = f_lean_nat_to_int(v7853_x_1.clone());
        ctor(0, [v7855_x_5.clone(), v7855_x_3.clone(), v7855_x_3.clone()], 3).u8(0, v7855_x_4).u8(1, v7855_x_2).u8(2, v7855_x_1).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.TimeZone.instInhabitedOffset", module = "Std.Time.Zoned.TimeZone")] pub c_l_std_time_timezone_instinhabitedoffset "Std.Time.TimeZone.instInhabitedOffset" = { let v7856_x_1 = nat(0); f_lean_nat_to_int(v7856_x_1.clone()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.TimeZone.instInhabitedTransition", module = "Std.Time.Zoned.ZoneRules")] pub c_l_std_time_timezone_instinhabitedtransition "Std.Time.TimeZone.instInhabitedTransition" = { c_l_std_time_timezone_instinhabitedtransition_default() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.TimeZone.instInhabitedTransition.default", module = "Std.Time.Zoned.ZoneRules")] pub c_l_std_time_timezone_instinhabitedtransition_default "Std.Time.TimeZone.instInhabitedTransition.default" = {
        let v7858_x_1 = c_l_std_time_timezone_instinhabitedlocaltimetype_default();
        let v7858_x_2 = f_l_std_time_internal_instinhabitedunitval_default_redarg();
        ctor(0, [v7858_x_2.clone(), v7858_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.TimeZone.instInhabitedZoneRules", module = "Std.Time.Zoned.ZoneRules")] pub c_l_std_time_timezone_instinhabitedzonerules "Std.Time.TimeZone.instInhabitedZoneRules" = { c_l_std_time_timezone_instinhabitedzonerules_default() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.TimeZone.instInhabitedZoneRules.default", module = "Std.Time.Zoned.ZoneRules")] pub c_l_std_time_timezone_instinhabitedzonerules_default "Std.Time.TimeZone.instInhabitedZoneRules.default" = {
        let v7860_x_1 = boxed(0);
        let _x_1 = nat(0);
        let v7860_x_2 = obj(lean_obj::LArray::<lean_obj::Obj>::new());
        let v7860_x_3 = c_l_std_time_timezone_instinhabitedlocaltimetype_default();
        ctor(0, [v7860_x_3.clone(), v7860_x_2.clone(), v7860_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.TimeZone.instOrdOffset", module = "Std.Time.Zoned.TimeZone")] pub c_l_std_time_timezone_instordoffset "Std.Time.TimeZone.instOrdOffset" = {
        let v7863_x_1 = obj(p_l_std_time_timezone_instordoffset_lam_0_boxed_0());
        let v7863_x_2 = obj(p_l_std_time_second_instordoffset_aux_1_boxed_0());
        obj(p_l_compareon_boxed_4(boxed(0), boxed(0), v7863_x_2.clone(), v7863_x_1.clone()))
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_timezone_offset_toisostring_closed_4 "Std.Time.TimeZone.Offset.toIsoString._closed_4" = { let x_1 = nat(0); f_lean_nat_to_int(x_1.clone()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.TimeZone.Offset.zero", module = "Std.Time.Zoned.TimeZone")] pub c_l_std_time_timezone_offset_zero "Std.Time.TimeZone.Offset.zero" = { c_l_std_time_timezone_offset_toisostring_closed_4() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.TimeZone.UTC", module = "Std.Time.Zoned.TimeZone")] pub c_l_std_time_timezone_utc "Std.Time.TimeZone.UTC" = {
        let v7865_x_1 = 0u8;
        let v7865_x_2 = s("UTC");
        let v7865_x_3 = c_l_std_time_timezone_offset_zero();
        ctor(0, [v7865_x_3.clone(), v7865_x_2.clone(), v7865_x_2.clone()], 1).u8(0, v7865_x_1).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.TimeZone.ZoneRules.UTC", module = "Std.Time.Zoned.ZoneRules")] pub c_l_std_time_timezone_zonerules_utc "Std.Time.TimeZone.ZoneRules.UTC" = {
        let v7868_x_1 = s("UTC");
        let v7869_x_1 = ctor(1, [v7868_x_1.clone()], 0).finish();
        let v7866_x_1 = nat(0);
        let v7869_x_2 = f_lean_nat_to_int(v7866_x_1.clone());
        f_l_std_time_timezone_zonerules_fixedoffsetzone(v7869_x_2.clone(), v7869_x_1.clone(), v7869_x_1.clone())
    } }
}
pub mod database;
