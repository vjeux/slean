//! Lean module `Std.Time.DateTime`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct(
    "Std.Time.DateTime",
    ctor = "_private.Std.Time.DateTime.0.Std.Time.DateTime.mk"
)]
pub struct DateTime {
    date: crate::Thunk<crate::lean_std::time::date_time::plain_date_time::PlainDateTime>,
    timestamp: crate::lean_std::time::date_time::timestamp::Timestamp,
    rules: crate::lean_std::time::zoned::zone_rules::ZoneRules,
    timezone: crate::lean_std::time::zoned::time_zone::TimeZone,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct DateTime;
}

pub mod plain_date_time;
pub mod timestamp;
pub mod wall_time;
