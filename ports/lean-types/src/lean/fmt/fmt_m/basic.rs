//! Lean module `Lean.Fmt.FmtM.Basic`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_enum("Lean.Fmt.TrailingGroup")]
#[derive(LeanInhabited)]
#[lean(default =<TrailingGroup as TrailingGroupApi>:: trailing (< crate::lean::fmt::fmt_m::attribute::TaggedDoc as crate::derive::Inhabited>:: default_value ()))]
pub enum TrailingGroup {
    Group {
        g: crate::lean::fmt::fmt_m::primitives::SepArray,
    },
    Trailing {
        t: crate::lean::fmt::fmt_m::attribute::TaggedDoc,
    },
}

#[lean_obj::lean_struct("_private.Lean.Fmt.FmtM.Basic.0.Lean.Fmt.QuantifierChain")]
#[derive(LeanInhabited)]
#[lean(default =<QuantifierChain as QuantifierChainApi>:: mk (< lean_obj::LArray<crate::lean::fmt::fmt_m::attribute::QuantifierHeadComponents>>:: new () ,<crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>:: missing ()))]
pub struct QuantifierChain {
    quantifiers: lean_obj::LArray<crate::lean::fmt::fmt_m::attribute::QuantifierHeadComponents>,
    body: crate::init::prelude::Syntax,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct TrailingGroup;
    pub struct QuantifierChain;
}
