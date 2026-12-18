//! Lean module `Lean.Data.Markdown.Parser.Emphasis`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Markdown.DelimSequence")]
#[derive(LeanInhabited)]
#[lean(extra(Inhabited = [&::lean_obj::Obj]))]
#[lean(default = <DelimSequence as DelimSequenceApi>::mk(<crate::init::data::string::defs::SlicePos as crate::init::data::string::defs::SlicePosApi>::mk(<crate::init::prelude::PosRaw as crate::init::prelude::PosRawApi>::mk(lean_obj::Nat::from_u64(0))), 65u32, lean_obj::Nat::from_u64(0), false, false))]
pub struct DelimSequence {
    start_pos: crate::init::data::string::defs::SlicePos,
    ch: u32,
    orig_len: lean_obj::Nat,
    can_open: bool,
    can_close: bool,
}

#[lean_obj::lean_enum("Lean.Markdown.InlineTok")]
#[lean(extra(Elim = [&::lean_obj::Obj]))]
pub enum InlineTok {
    Inline {
        i: crate::lean::data::markdown::inline::Inline,
    },
    Delim {
        seq: DelimSequence,
    },
}

#[lean_obj::lean_struct(
    "_private.Lean.Data.Markdown.Parser.Emphasis.0.Lean.Markdown.DelimiterMatchState"
)]
pub struct DelimiterMatchState {
    delimiters: lean_obj::LArray<OpenerFrame>,
    output: lean_obj::LArray<crate::lean::data::markdown::inline::Inline>,
    math_openers: lean_obj::LArray<
        crate::Prod<
            crate::init::data::string::defs::SlicePos,
            crate::Prod<lean_obj::Nat, lean_obj::Nat>,
        >,
    >,
    openers_bottom: crate::init::data::vector::basic::Vector<lean_obj::Nat>,
}

#[lean_obj::lean_struct("_private.Lean.Data.Markdown.Parser.Emphasis.0.Lean.Markdown.OpenerFrame")]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited))]
#[lean(default = <OpenerFrame as OpenerFrameApi>::mk(65u32, <crate::init::data::string::defs::SlicePos as crate::init::data::string::defs::SlicePosApi>::mk(<crate::init::prelude::PosRaw as crate::init::prelude::PosRawApi>::mk(lean_obj::Nat::from_u64(0))), lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0), false, lean_obj::Nat::from_u64(0)))]
pub struct OpenerFrame {
    ch: u32,
    start_pos: crate::init::data::string::defs::SlicePos,
    orig_len: lean_obj::Nat,
    remaining: lean_obj::Nat,
    can_close: bool,
    out_idx: lean_obj::Nat,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct DelimSequence;
    pub struct DelimiterMatchState;
    pub struct InlineTok;
    pub struct OpenerFrame;
}
