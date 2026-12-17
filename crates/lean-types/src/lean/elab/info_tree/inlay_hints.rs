//! Lean module `Lean.Elab.InfoTree.InlayHints`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Elab.InlayHint")]
pub struct InlayHint {
    to_inlay_hint_info: InlayHintInfo,
    lctx: crate::lean::local_context::LocalContext,
    deferred_resolution: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Elab.InlayHintInfo")]
pub struct InlayHintInfo {
    position: crate::init::prelude::PosRaw,
    label: InlayHintLabel,
    #[lean("kind?")]
    kind_q: crate::Option<crate::Boxed<InlayHintKind>>,
    text_edits: lean_obj::LArray<InlayHintTextEdit>,
    #[lean("tooltip?")]
    tooltip_q: crate::Option<lean_obj::LString>,
    padding_left: bool,
    padding_right: bool,
}

#[lean_obj::lean_enum("Lean.Elab.InlayHintKind")]
pub enum InlayHintKind {
    Type,
    Parameter,
}

#[lean_obj::lean_enum("Lean.Elab.InlayHintLabel")]
pub enum InlayHintLabel {
    Name {
        n: lean_obj::LString,
    },
    Parts {
        p: lean_obj::LArray<InlayHintLabelPart>,
    },
}

#[lean_obj::lean_struct("Lean.Elab.InlayHintLabelPart")]
pub struct InlayHintLabelPart {
    value: lean_obj::LString,
    #[lean("tooltip?")]
    tooltip_q: crate::Option<lean_obj::LString>,
    #[lean("location?")]
    location_q: crate::Option<InlayHintLinkLocation>,
}

#[lean_obj::lean_struct("Lean.Elab.InlayHintLinkLocation")]
pub struct InlayHintLinkLocation {
    module: crate::init::prelude::Name,
    range: crate::lean::syntax::Range,
}

#[lean_obj::lean_struct("Lean.Elab.InlayHintTextEdit")]
#[derive(LeanBEq)]
pub struct InlayHintTextEdit {
    range: crate::lean::syntax::Range,
    new_text: lean_obj::LString,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct InlayHint;
    pub struct InlayHintInfo;
    pub struct InlayHintLabel;
    pub struct InlayHintLabelPart;
    pub struct InlayHintLinkLocation;
    pub struct InlayHintTextEdit;
}
