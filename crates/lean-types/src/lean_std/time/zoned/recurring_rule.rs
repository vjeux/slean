//! Lean module `Std.Time.Zoned.RecurringRule`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Std.Time.TimeZone.DaylightSavingRule")]
#[derive(LeanRepr)]
pub struct DaylightSavingRule {
    name: lean_obj::LString,
    offset: crate::lean_std::time::zoned::time_zone::Offset,
    start: crate::Option<TransitionRule>,
    #[lean("end_")]
    end_: crate::Option<TransitionRule>,
}

#[lean_obj::lean_struct("Std.Time.TimeZone.RecurringRule")]
#[derive(LeanRepr)]
pub struct RecurringRule {
    std_name: lean_obj::LString,
    std_offset: crate::lean_std::time::zoned::time_zone::Offset,
    dst: crate::Option<DaylightSavingRule>,
}

#[lean_obj::lean_struct("Std.Time.TimeZone.TransitionRule")]
#[derive(LeanRepr)]
#[lean(reprfield = "spec", get = spec)]
#[lean(reprfield = "time", get = time, inst = "Std.Time.Second.instReprOffset")]
pub struct TransitionRule {
    spec: TransitionSpec,
    time: crate::lean_std::time::internal::unit_val::UnitVal,
}

#[lean_obj::lean_enum("Std.Time.TimeZone.TransitionSpec")]
#[derive(LeanRepr)]
#[lean(skip(Elim))]
#[lean(reprctor = "Std.Time.TimeZone.TransitionSpec.mwd", variant = Mwd, args(month = "Std.Time.Month.instReprOrdinal", week = "Std.Time.Week.Aligned.instReprOrdinal", day = "Std.Time.Weekday.instReprOrdinal"))]
#[lean(reprctor = "Std.Time.TimeZone.TransitionSpec.julian", variant = Julian, args(day = "Std.Time.Internal.Bounded.instRepr int:1 int:365"))]
#[lean(reprctor = "Std.Time.TimeZone.TransitionSpec.julian0", variant = Julian0, args(day = "Std.Time.Internal.Bounded.instRepr int:0 int:365"))]
pub enum TransitionSpec {
    Mwd {
        month: lean_obj::Obj,
        week: lean_obj::Obj,
        day: lean_obj::Obj,
    },
    Julian {
        day: lean_obj::Obj,
    },
    Julian0 {
        day: lean_obj::Obj,
    },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct DaylightSavingRule;
    pub struct RecurringRule;
    pub struct TransitionRule;
    pub struct TransitionSpec;
}
