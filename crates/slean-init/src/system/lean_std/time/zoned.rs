//! Std.Time's zone rules (src/Std/Time/Zoned/ZoneRules.lean, TimeZone.lean and
//! Zoned/Database/Windows.lean).

use lean_obj::{Int, LArray, LString, Obj, Value as _};
use lean_types::lean_std::time::internal::unit_val::UnitVal;
use lean_types::lean_std::time::zoned::recurring_rule::{TransitionRule, TransitionRuleApi as _};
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
        assert_eq!(super::iso_offset(0), "+00:00");
        assert_eq!(super::iso_offset(-8 * 3600), "-08:00");
        assert_eq!(super::iso_offset(5 * 3600 + 45 * 60), "+05:45");
        assert_eq!(super::iso_offset(-(3600 + 1)), "-01:00");
    }
}
