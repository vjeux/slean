//! Lean module `Std.Time.Zoned.RecurringRule`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Std.Time.TimeZone.DaylightSavingRule")]
pub struct DaylightSavingRule {
    name: lean_obj::LString,
    offset: crate::lean_std::time::zoned::time_zone::Offset,
    start: crate::Option<TransitionRule>,
    #[lean("end_")]
    end_: crate::Option<TransitionRule>,
}

#[lean_obj::lean_struct("Std.Time.TimeZone.RecurringRule")]
pub struct RecurringRule {
    std_name: lean_obj::LString,
    std_offset: crate::lean_std::time::zoned::time_zone::Offset,
    dst: crate::Option<DaylightSavingRule>,
}

#[lean_obj::lean_struct("Std.Time.TimeZone.TransitionRule")]
pub struct TransitionRule {
    spec: TransitionSpec,
    time: crate::lean_std::time::internal::unit_val::UnitVal,
}

#[lean_obj::lean_enum("Std.Time.TimeZone.TransitionSpec")]
#[lean(skip(Elim))]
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
