//! Lean module `Std.Time.Zoned.Database.TzIf`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Std.Time.TimeZone.TZif.Header")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(borrowed(Repr))]
#[lean(default = <Header as HeaderApi>::mk(0u8, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32))]
pub struct Header {
    version: u8,
    isutcnt: u32,
    isstdcnt: u32,
    leapcnt: u32,
    timecnt: u32,
    typecnt: u32,
    charcnt: u32,
}

#[lean_obj::lean_struct("Std.Time.TimeZone.TZif.LeapSecond")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(default = <LeapSecond as LeapSecondApi>::mk(lean_obj::Int::from_i64(0), lean_obj::Int::from_i64(0)))]
pub struct LeapSecond {
    transition_time: lean_obj::Int,
    correction: lean_obj::Int,
}

#[lean_obj::lean_struct("Std.Time.TimeZone.TZif.LocalTimeType")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(borrowed(Repr))]
#[lean(default = <LocalTimeType as LocalTimeTypeApi>::mk(lean_obj::Int::from_i64(0), false, 0u8))]
pub struct LocalTimeType {
    gmt_offset: lean_obj::Int,
    is_dst: bool,
    abbreviation_index: u8,
}

#[lean_obj::lean_struct("Std.Time.TimeZone.TZif.TZif")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(default = <TZif as TZifApi>::mk(<TZifV1 as crate::derive::Inhabited>::default_value(), <crate::Option<TZifV2> as crate::OptionApi<_>>::none()))]
pub struct TZif {
    v1: TZifV1,
    v2: crate::Option<TZifV2>,
}

#[lean_obj::lean_struct("Std.Time.TimeZone.TZif.TZifV1")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(default = <TZifV1 as TZifV1Api>::mk(<Header as crate::derive::Inhabited>::default_value(), <lean_obj::LArray<lean_obj::Int>>::new(), <lean_obj::LArray<crate::Boxed<u8>>>::new(), <lean_obj::LArray<LocalTimeType>>::new(), <lean_obj::LArray<lean_obj::LString>>::new(), <lean_obj::LArray<LeapSecond>>::new(), <lean_obj::LArray<crate::Boxed<bool>>>::new(), <lean_obj::LArray<crate::Boxed<bool>>>::new()))]
pub struct TZifV1 {
    header: Header,
    transition_times: lean_obj::LArray<lean_obj::Int>,
    transition_indices: lean_obj::LArray<crate::Boxed<u8>>,
    local_time_types: lean_obj::LArray<LocalTimeType>,
    abbreviations: lean_obj::LArray<lean_obj::LString>,
    leap_seconds: lean_obj::LArray<LeapSecond>,
    std_wall_indicators: lean_obj::LArray<crate::Boxed<bool>>,
    ut_local_indicators: lean_obj::LArray<crate::Boxed<bool>>,
}

#[lean_obj::lean_struct("Std.Time.TimeZone.TZif.TZifV2")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(default = <TZifV2 as TZifV2Api>::mk(<TZifV1 as crate::derive::Inhabited>::default_value(), <crate::Option<lean_obj::LString> as crate::OptionApi<_>>::none()))]
pub struct TZifV2 {
    to_t_zif_v1: TZifV1,
    footer: crate::Option<lean_obj::LString>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Header;
    pub struct LeapSecond;
    pub struct LocalTimeType;
    pub struct TZif;
    pub struct TZifV1;
    pub struct TZifV2;
}
