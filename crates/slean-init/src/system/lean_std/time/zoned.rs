//! Std.Time's zone rules (src/Std/Time/Zoned/ZoneRules.lean, TimeZone.lean and
//! Zoned/Database/Windows.lean).

use lean_obj::{Int, LArray, LString, Obj, Value as _};
use lean_types::lean_std::time::internal::unit_val::UnitVal;
use lean_types::lean_std::time::zoned::recurring_rule::{
    TransitionRule, TransitionRuleApi as _, TransitionSpec, TransitionSpecView,
};
use lean_types::lean_std::time::zoned::time_zone::{Offset, TimeZone, TimeZoneApi as _};
use lean_types::lean_std::time::zoned::zone_rules::{
    LocalTimeType, LocalTimeTypeApi as _, StdWall, UTLocal, ZoneRules, ZoneRulesApi as _,
};
use lean_types::{Option, OptionApi as _};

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
}

/// `transitionUtcSeconds rule year wallOffset` (private): the UTC second of `rule`'s transition in
/// `year`, `(rule.spec.toEpochDay year).toSeconds + rule.time - wallOffset.second`.
#[lean_obj::lean_export(
    "_private.Std.Time.Zoned.ZoneRules.0.Std.Time.TimeZone.RecurringRule.transitionUtcSeconds",
    boxed
)]
pub fn transition_utc_seconds(rule: TransitionRule, year: Int, wall_offset: &Offset) -> UnitVal {
    let day =
        lean_calls::lean_std::time::zoned::recurring_rule::to_epoch_day(rule.spec().clone(), year);
    let secs = Int::cast_ref(day.as_obj())
        .mul(&Int::from_i64(86_400))
        .add(Int::cast_ref(rule.time().as_obj()))
        .sub(Int::cast_ref(wall_offset.as_obj()));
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
    let iso = || LString::new(&iso_offset(int(second.as_obj())));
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
    /// spec 002 FR29: `Offset.toIsoString _ true`.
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
        assert_eq!(iso(-(9 * 3600 + 30 * 60), false), "-0930");
        assert_eq!(iso(14 * 3600, true), "+14:00");
        assert_eq!(super::iso_offset(0), "+00:00");
        assert_eq!(super::iso_offset(-8 * 3600), "-08:00");
        assert_eq!(super::iso_offset(5 * 3600 + 45 * 60), "+05:45");
        assert_eq!(super::iso_offset(-(3600 + 1)), "-01:00");
    }
}

/// `Std.Time.TimeZone.Offset.toIsoString offset colon`: `±HH:MM`, or `±HHMM` without the colon
/// (the hours `time.toHours`, the minutes `(time.tmod 3600).ediv 60` of the offset's magnitude).
#[lean_obj::lean_export("Std.Time.TimeZone.Offset.toIsoString", boxed)]
pub fn offset_to_iso_string(offset: Offset, colon: bool) -> LString {
    let s = iso_offset(int(offset.as_obj()));
    LString::new(&if colon { s } else { s.replacen(':', "", 1) })
}

/// `Std.Time.TimeZone.TransitionSpec.toEpochDay spec year`: the epoch day of the spec's
/// transition in `year` (`toEpochDayMWD`, `toEpochDayJulian`, `toEpochDayJulian0`).
#[lean_obj::lean_export("Std.Time.TimeZone.TransitionSpec.toEpochDay")]
pub fn transition_spec_to_epoch_day(spec: TransitionSpec, year: Int) -> UnitVal {
    use super::format::{days_in_month, is_leap, to_epoch_day, weekday};
    let y = year.to_i64().unwrap_or(0);
    let i = |o: &Obj| Int::cast_ref(o).to_i64().unwrap_or(0);
    let day = match spec.view() {
        TransitionSpecView::Mwd { month, week, day } => {
            let (m, w, d) = (i(month), i(week), i(day));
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
            let n = i(day);
            let extra = i64::from(is_leap(y) && n >= 60);
            to_epoch_day(y, 1, 1) + n - 1 + extra
        }
        TransitionSpecView::Julian0 { day } => to_epoch_day(y, 1, 1) + i(day),
    };
    UnitVal::from_obj(Int::from_i64(day).into_obj())
}
