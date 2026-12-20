//! Lean module `Lean.Fmt.FmtM.Primitives`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Fmt.TaggedDoc.PseudoDedented", trivial)]
#[derive(LeanInhabited)]
#[lean(default =<PseudoDedented as PseudoDedentedApi>:: mk (< crate::lean::fmt::fmt_m::attribute::TaggedDoc as crate::derive::Inhabited>:: default_value ()))]
pub struct PseudoDedented {
    dedented_variant: crate::lean::fmt::fmt_m::attribute::TaggedDoc,
}

#[lean_obj::lean_enum("Lean.Fmt.TaggedDoc.RawFallback", inductive)]
#[derive(LeanInhabited)]
#[lean(default =<RawFallback as RawFallbackApi>:: mk_ ())]
pub enum RawFallback {
    #[lean(fn = mk_)]
    Mk,
}

#[lean_obj::lean_struct("Lean.Fmt.TaggedDoc.SepArray", trivial)]
pub struct SepArray {
    elems_and_seps: lean_obj::LArray<crate::lean::fmt::fmt_m::attribute::TaggedDoc>,
}

#[lean_obj::lean_struct("Lean.Fmt.TaggedDoc.Sticky")]
#[derive(LeanInhabited)]
#[lean(default =<Sticky as StickyApi>:: mk (< crate::lean::fmt::fmt_m::attribute::TaggedDoc as crate::derive::Inhabited>:: default_value () ,<StickynessKind as crate::derive::Inhabited>:: default_value ()))]
pub struct Sticky {
    sticky_variant: crate::lean::fmt::fmt_m::attribute::TaggedDoc,
    #[lean(scalar = u8)]
    kind: StickynessKind,
}

#[lean_obj::lean_enum("Lean.Fmt.TaggedDoc.StickynessKind")]
#[derive(LeanBEq, LeanInhabited)]
#[lean(default = StickynessKind::Coequal)]
pub enum StickynessKind {
    Coequal,
    PreferSticky,
    PreferUnsticky,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct PseudoDedented;
    pub struct RawFallback;
    pub struct SepArray;
    pub struct Sticky;
}
