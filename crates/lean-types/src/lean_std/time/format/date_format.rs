//! Lean module `Std.Time.Format.DateFormat`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Std.Time.DateFormat")]
pub struct DateFormat {
    #[lean(scalar = u8)]
    first_day_of_week: crate::lean_std::time::date::unit::weekday::Weekday,
    minimal_days_in_first_week: lean_obj::Obj,
    symbols: DateFormatSymbols,
}

#[lean_obj::lean_struct("Std.Time.DateFormatSymbols")]
pub struct DateFormatSymbols {
    month_long: crate::init::data::vector::basic::Vector<lean_obj::LString>,
    month_short: crate::init::data::vector::basic::Vector<lean_obj::LString>,
    month_narrow: crate::init::data::vector::basic::Vector<lean_obj::LString>,
    weekday_long: crate::init::data::vector::basic::Vector<lean_obj::LString>,
    weekday_short: crate::init::data::vector::basic::Vector<lean_obj::LString>,
    weekday_narrow: crate::init::data::vector::basic::Vector<lean_obj::LString>,
    weekday_two_letter: crate::init::data::vector::basic::Vector<lean_obj::LString>,
    era_short: crate::init::data::vector::basic::Vector<lean_obj::LString>,
    era_long: crate::init::data::vector::basic::Vector<lean_obj::LString>,
    era_narrow: crate::init::data::vector::basic::Vector<lean_obj::LString>,
    quarter_short: crate::init::data::vector::basic::Vector<lean_obj::LString>,
    quarter_long: crate::init::data::vector::basic::Vector<lean_obj::LString>,
    quarter_narrow: crate::init::data::vector::basic::Vector<lean_obj::LString>,
    am_short: lean_obj::LString,
    pm_short: lean_obj::LString,
    am_long: lean_obj::LString,
    pm_long: lean_obj::LString,
    am_narrow: lean_obj::LString,
    pm_narrow: lean_obj::LString,
    day_period_short: DayPeriodSymbols,
    day_period_long: DayPeriodSymbols,
    day_period_narrow: DayPeriodSymbols,
    extended_day_period_short: crate::init::data::vector::basic::Vector<lean_obj::LString>,
    extended_day_period_long: crate::init::data::vector::basic::Vector<lean_obj::LString>,
    extended_day_period_narrow: crate::init::data::vector::basic::Vector<lean_obj::LString>,
}

#[lean_obj::lean_struct("Std.Time.DayPeriodSymbols")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(default = <DayPeriodSymbols as DayPeriodSymbolsApi>::mk(lean_obj::LString::new(""), lean_obj::LString::new(""), lean_obj::LString::new(""), lean_obj::LString::new("")))]
pub struct DayPeriodSymbols {
    am: lean_obj::LString,
    pm: lean_obj::LString,
    noon: lean_obj::LString,
    midnight: lean_obj::LString,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct DateFormat;
    pub struct DateFormatSymbols;
    pub struct DayPeriodSymbols;
}
