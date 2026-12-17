//! Lean module `Lean.Server.FileWorker.InlayHints`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Server.FileWorker.InlayHintState")]
#[derive(LeanInhabited)]
#[lean(default = <InlayHintState as InlayHintStateApi>::mk(<lean_obj::LArray<crate::lean::elab::info_tree::inlay_hints::InlayHintInfo>>::new(), lean_obj::Nat::from_u64(0), <crate::Option<lean_obj::Nat> as crate::OptionApi<_>>::none(), false))]
pub struct InlayHintState {
    old_inlay_hints: lean_obj::LArray<crate::lean::elab::info_tree::inlay_hints::InlayHintInfo>,
    old_finished_snaps: lean_obj::Nat,
    #[lean("lastEditTimestamp?")]
    last_edit_timestamp_q: crate::Option<lean_obj::Nat>,
    is_first_request_after_edit: bool,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct InlayHintState;
}
