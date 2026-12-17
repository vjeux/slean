//! Lean module `Lake.Toml.Data.DateTime`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lake.Toml.DateTime")]
#[derive(LeanInhabited, LeanDecidableEq)]
#[lean(owned(DecidableEq))]
#[lean(default = <DateTime as DateTimeApi>::offset_date_time(<crate::lake::util::date::Date as crate::derive::Inhabited>::default_value(), <Time as crate::derive::Inhabited>::default_value(), <crate::Option<crate::Prod<crate::Boxed<bool>, Time>> as crate::OptionApi<_>>::none()))]
pub enum DateTime {
    OffsetDateTime {
        date: crate::lake::util::date::Date,
        time: Time,
        #[lean("offset?")]
        offset_q: crate::Option<crate::Prod<crate::Boxed<bool>, Time>>,
    },
    LocalDateTime {
        date: crate::lake::util::date::Date,
        time: Time,
    },
    LocalDate {
        date: crate::lake::util::date::Date,
    },
    LocalTime {
        time: Time,
    },
}

#[lean_obj::lean_struct("Lake.Toml.Time")]
#[derive(LeanInhabited, LeanDecidableEq)]
#[lean(default = <Time as TimeApi>::mk(lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0)))]
pub struct Time {
    hour: lean_obj::Nat,
    minute: lean_obj::Nat,
    second: lean_obj::Nat,
    frac_exponent: lean_obj::Nat,
    frac_mantissa: lean_obj::Nat,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct DateTime;
    pub struct Time;
}
