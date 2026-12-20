//! Lean module `Lean.Fmt.FmtM.Comments`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Fmt.Comment.Rendering")]
#[derive(LeanInhabited)]
#[lean(default =<Rendering as RenderingApi>:: mk (lean_obj::LString::new (""), false))]
pub struct Rendering {
    rendered: lean_obj::LString,
    is_multi_line: bool,
}

#[lean_obj::lean_struct("_private.Lean.Fmt.FmtM.Comments.0.Lean.Fmt.PendingComment")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(default =<PendingComment as PendingCommentApi>:: mk (< crate::lean::fmt::fmt_m::attribute::Comment as crate::derive::Inhabited>:: default_value (), lean_obj::LString::new (""), lean_obj::Nat::from_u64 (0) ,<crate::init::prelude::PosRaw as crate::init::prelude::PosRawApi>:: mk (lean_obj::Nat::from_u64 (0)) ,<crate::init::prelude::PosRaw as crate::init::prelude::PosRawApi>:: mk (lean_obj::Nat::from_u64 (0))))]
pub struct PendingComment {
    to_comment: crate::lean::fmt::fmt_m::attribute::Comment,
    raw: lean_obj::LString,
    start_column_offset: lean_obj::Nat,
    start_pos: crate::init::prelude::PosRaw,
    end_pos: crate::init::prelude::PosRaw,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Rendering;
    pub struct PendingComment;
}
