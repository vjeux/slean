//! Lean module `Std.Time.Zoned.ZoneRules`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Std.Time.TimeZone.LocalTimeType")]
#[derive(LeanRepr)]
pub struct LocalTimeType {
    gmt_offset: crate::lean_std::time::zoned::time_zone::Offset,
    is_dst: bool,
    abbreviation: lean_obj::LString,
    #[lean(scalar = u8)]
    wall: StdWall,
    #[lean(scalar = u8)]
    ut_local: UTLocal,
    identifier: lean_obj::LString,
}

#[lean_obj::lean_enum("Std.Time.TimeZone.StdWall")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(skip(Elim))]
#[lean(default = crate::lean_std::time::zoned::zone_rules::StdWall::Wall)]
pub enum StdWall {
    Wall,
    Standard,
}

#[lean_obj::lean_struct("Std.Time.TimeZone.Transition")]
#[derive(LeanRepr)]
#[lean(reprfield = "time", get = time, inst = "Std.Time.Second.instReprOffset")]
#[lean(reprfield = "localTimeType", get = local_time_type)]
pub struct Transition {
    time: crate::lean_std::time::internal::unit_val::UnitVal,
    local_time_type: LocalTimeType,
}

#[lean_obj::lean_enum("Std.Time.TimeZone.UTLocal")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(skip(Elim))]
#[lean(default = crate::lean_std::time::zoned::zone_rules::UTLocal::Ut)]
pub enum UTLocal {
    Ut,
    Local,
}

#[lean_obj::lean_struct("Std.Time.TimeZone.ZoneRules")]
#[derive(LeanRepr)]
pub struct ZoneRules {
    initial_local_time_type: LocalTimeType,
    transitions: lean_obj::LArray<Transition>,
    transition_rule: crate::Option<crate::lean_std::time::zoned::recurring_rule::RecurringRule>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct LocalTimeType;
    pub struct Transition;
    pub struct ZoneRules;
}
