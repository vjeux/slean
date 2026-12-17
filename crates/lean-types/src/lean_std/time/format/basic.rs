//! Lean module `Std.Time.Format.Basic`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Std.Time.Awareness")]
#[lean(skip(Elim))]
pub enum Awareness {
    Only(crate::lean_std::time::zoned::time_zone::TimeZone),
    Any,
}

#[lean_obj::lean_struct("Std.Time.FormatConfig")]
pub struct FormatConfig {
    allow_leap_seconds: bool,
    dateformat: crate::lean_std::time::format::date_format::DateFormat,
}

#[lean_obj::lean_enum("Std.Time.FormatPart")]
#[derive(LeanRepr)]
#[lean(skip(Elim))]
pub enum FormatPart {
    String {
        val: lean_obj::LString,
    },
    Modifier {
        modifier: crate::lean_std::time::format::modifier::Modifier,
    },
}

#[lean_obj::lean_struct("Std.Time.GenericFormat")]
pub struct GenericFormat {
    config: FormatConfig,
    string: crate::List<FormatPart>,
}

#[lean_obj::lean_enum("_private.Std.Time.Format.Basic.0.Std.Time.Reason")]
#[derive(LeanBEq)]
#[lean(skip(Elim))]
pub enum Reason {
    Yes,
    No,
    Optional,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Awareness;
    pub struct FormatConfig;
    pub struct FormatPart;
    pub struct GenericFormat;
}
